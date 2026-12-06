import RISCV.User.Env.SymExec.Loop

/-!
# Programs that transform their input block by block

`blocksOut f l` is the output of a filter that reads its input in blocks of 64 bytes and writes
`f b` for each full block `b`, ignoring the bytes after the last full block.

`filter_correct` derives that a program behaves so from three facts about where its runs go
from three kinds of states. Each kind carries the bytes taken from the input but not yet answered
for (`p`):
* `O`: at the start of a block, nothing pending;
* `I`: in the middle of a block;
* `F`: with a full block pending.
From `O` and `I` a run either exits, with nothing left to write, or reads at least one byte and
reaches `I` or `F`; from `F` it writes `f` of the block and reaches `O`. The proof is by induction
on twice the length of the input left, plus one at `F`.
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- the output for the full blocks of 64 bytes of `l` -/
def blocksOut (f : List UInt8 → List UInt8) (l : List UInt8) : List UInt8 :=
  if 64 ≤ l.length then f (l.take 64) ++ blocksOut f (l.drop 64) else []
termination_by l.length

theorem blocksOut_short (f : List UInt8 → List UInt8) {l : List UInt8} (h : l.length < 64) :
    blocksOut f l = [] := by
  rw [blocksOut, if_neg (by omega)]

theorem blocksOut_block (f : List UInt8 → List UInt8) {b : List UInt8} (h : b.length = 64)
    (l : List UInt8) : blocksOut f (b ++ l) = f b ++ blocksOut f l := by
  rw [blocksOut, if_pos (by simp; omega)]
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]

section
variable (c : Choices) (f : List UInt8 → List UInt8)

/-- the run stops: it exits with status 0, and the world is final -/
def Exits (s : State) (w : World) (pos : Nat) (M : Mem) : Prop :=
  ∀ fuel, runIO (fuel + 1) s w c pos M = .done w (.exit 0) "exit_group"

/-- where a run from `O` or `I` goes, from world `w` with `p` pending -/
def Moves (I F : State → World → Nat → Mem → List UInt8 → Prop) (w : World) (p : List UInt8)
    (s' : State) (w' : World) (pos' : Nat) (M' : Mem) : Prop :=
  w'.os = w.os ∧ w'.err = w.err ∧ w'.out = w.out ∧
  ((Exits c s' w' pos' M' ∧ (p ++ w.stdin).length < 64) ∨
   (w'.stdin.length < w.stdin.length ∧ ∃ p', p' ++ w'.stdin = p ++ w.stdin ∧
     (I s' w' pos' M' p' ∨ F s' w' pos' M' p')))

/-- **A block filter.** -/
theorem filter_correct (O I F : State → World → Nat → Mem → List UInt8 → Prop)
    (hO : ∀ s w pos M p, O s w pos M p → Reaches c s w pos M (Moves c I F w p))
    (hI : ∀ s w pos M p, I s w pos M p → Reaches c s w pos M (Moves c I F w p))
    (hF : ∀ s w pos M p, F s w pos M p → Reaches c s w pos M (fun s' w' pos' M' =>
      w'.os = w.os ∧ w'.err = w.err ∧ w'.stdin = w.stdin ∧ w'.out = w.out ++ f p ∧
      p.length = 64 ∧ O s' w' pos' M' [])) :
    ∀ s w pos M, O s w pos M [] → Reaches c s w pos M (fun s' w' pos' M' =>
      Exits c s' w' pos' M' ∧ w'.os = w.os ∧ w'.err = w.err ∧ w'.out = w.out ++ blocksOut f w.stdin) := by
  -- the goal from each kind of state, with what is pending
  let Goal (w : World) (p : List UInt8) (s' : State) (w' : World) (pos' : Nat) (M' : Mem) : Prop :=
    Exits c s' w' pos' M' ∧ w'.os = w.os ∧ w'.err = w.err ∧ w'.out = w.out ++ blocksOut f (p ++ w.stdin)
  have key : ∀ m, (∀ s w pos M p, 2 * w.stdin.length ≤ m → (O s w pos M p ∨ I s w pos M p) →
        Reaches c s w pos M (Goal w p)) ∧
      (∀ s w pos M p, 2 * w.stdin.length + 1 ≤ m → F s w pos M p → Reaches c s w pos M (Goal w p)) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
    -- from `O` or `I`
    have hOI : ∀ s w pos M p, 2 * w.stdin.length ≤ m → Reaches c s w pos M (Moves c I F w p) →
        Reaches c s w pos M (Goal w p) := by
      intro s w pos M p hm hr
      refine hr.trans ?_
      rintro s' w' pos' M' ⟨hos, herr, hout, hx | ⟨hlt, p', hp', hn⟩⟩
      · exact Reaches.refl ⟨hx.1, hos, herr, by rw [hout, blocksOut_short f hx.2, List.append_nil]⟩
      · have r : Reaches c s' w' pos' M' (Goal w' p') := by
          rcases hn with hn | hn
          · exact (ih (2 * w'.stdin.length) (by omega)).1 _ _ _ _ _ (Nat.le_refl _) (Or.inr hn)
          · exact (ih (2 * w'.stdin.length + 1) (by omega)).2 _ _ _ _ _ (Nat.le_refl _) hn
        refine r.mono ?_
        rintro s2 w2 pos2 M2 ⟨hx, hos2, herr2, hout2⟩
        exact ⟨hx, hos2.trans hos, herr2.trans herr, by rw [hout2, hout, hp']⟩
    refine ⟨fun s w pos M p hm hn => ?_, fun s w pos M p hm hn => ?_⟩
    · rcases hn with hn | hn
      · exact hOI s w pos M p hm (hO s w pos M p hn)
      · exact hOI s w pos M p hm (hI s w pos M p hn)
    · refine (hF s w pos M p hn).trans ?_
      rintro s' w' pos' M' ⟨hos, herr, hin, hout, hl, hn'⟩
      have r := (ih (2 * w'.stdin.length) (by rw [hin]; omega)).1 _ _ _ _ _ (Nat.le_refl _) (Or.inl hn')
      refine r.mono ?_
      rintro s2 w2 pos2 M2 ⟨hx, hos2, herr2, hout2⟩
      refine ⟨hx, hos2.trans hos, herr2.trans herr, ?_⟩
      rw [hout2, hout, List.nil_append, hin, blocksOut_block f hl, List.append_assoc]
  intro s w pos M h
  exact ((key (2 * w.stdin.length)).1 s w pos M [] (Nat.le_refl _) (Or.inl h)).mono
    (fun _ _ _ _ g => g)

end

end RV64.User.Env.SymExec
