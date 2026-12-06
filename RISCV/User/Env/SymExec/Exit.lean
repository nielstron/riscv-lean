import RISCV.User.Env.SymExec.Argv

/-!
# Whole runs

`start_sym`: a run of the image starts in a related state. `observe_of_reaches`: a run that
reaches an `exit_group` is observed with the world at that point. `isEcall` lets a proof check by
computation that the executor stopped at a system call.
-/

namespace RV64.User.Env.SymExec

open RV64.User

def isEcall (P : Prog) (ss : SState) : Bool :=
  match symStep P ss with
  | .ecall => true
  | _ => false

theorem symStep_of_isEcall {P : Prog} {ss : SState} (h : isEcall P ss = true) : symStep P ss = .ecall := by
  unfold isEcall at h
  split at h
  · assumption
  · cases h

theorem image_ofElfChunks {cs : List Nat} {n : Nat} {L : Elf.Layout}
    (h : Elf.layout ⟨chunkByte cs n, n⟩ = .ok L) : Image.ofElfChunks cs n = imgOf cs n L := by
  simp [Image.ofElfChunks, h, imgOf]

/-- the layout of an executable, if it has one -/
def layoutOf (cs : List Nat) (n : Nat) : Elf.Layout :=
  match Elf.layout ⟨chunkByte cs n, n⟩ with
  | .ok L => L
  | .error _ => ⟨[], 0, 0, 0, 0⟩

def layoutOk (cs : List Nat) (n : Nat) : Bool :=
  match Elf.layout ⟨chunkByte cs n, n⟩ with
  | .ok _ => true
  | .error _ => false

theorem layout_eq {cs : List Nat} {n : Nat} (h : layoutOk cs n = true) :
    Elf.layout ⟨chunkByte cs n, n⟩ = .ok (layoutOf cs n) := by
  unfold layoutOk at h
  unfold layoutOf
  split at h
  · rename_i L e; rw [e]
  · cases h

/-- the memory table a run of the image starts with -/
def startMem (img : Image) (wi : WorldInput) (c : Choices) : Mem :=
  { base := (entryState img wi c).mem,
    baseRanges := img.segments.map (fun (lo, bs, _) => (lo, lo + bs.size)) ++
      [((entryState img wi c).getX 2 |>.toNat, stackTop)] }

theorem runImage_eq (img : Image) (wi : WorldInput) (c : Choices) (k : Nat) :
    runImage img wi c k = runIO k (entryState img wi c) (initWorld img wi) c entryChoices (startMem img wi c) :=
  rfl

theorem start_sym {cs : List Nat} {n : Nat} {L : Elf.Layout} {wi : WorldInput} {c : Choices}
    (hseg : SegsOk n L = true) (hwf : (entrySState L).wf = true) (hv : wi.Valid) :
    Sym (Prog.ofLayout cs n L) (entryEnv (imgOf cs n L) wi c) (entrySState L)
      (entryState (imgOf cs n L) wi c) (initWorld (imgOf cs n L) wi) (startMem (imgOf cs n L) wi c) := by
  refine ⟨?_, entry_rel hseg hwf hv, ?_⟩
  · simp [initWorld, Prog.ofLayout, imgOf, Image.ofLayout, stackRegion]
  · funext a
    simp [Mem.read, startMem]

theorem observe_of_reaches {c : Choices} {s : State} {w : World} {pos : Nat} {M : Mem}
    {wd : World} {f : Finish} {why : String}
    (h : Reaches c s w pos M (fun s' w' pos' M' => ∀ fuel, runIO (fuel + 1) s' w' c pos' M' = .done wd f why)) :
    ∃ k, runIO k s w c pos M = .done wd f why := by
  obtain ⟨n, s', w', pos', M', e, hd⟩ := h
  exact ⟨1 + n, by rw [e 1, hd 0]⟩

end RV64.User.Env.SymExec
