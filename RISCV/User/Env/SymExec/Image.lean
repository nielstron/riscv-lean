import RISCV.User.Env.SymExec.Entry
import RISCV.User.Env.Lemmas

/-!
# What the executor knows of a loaded executable is true

`Image.ofElfChunks cs n` maps the segments of the layout `L`; `Prog.ofLayout cs n L` reads the
same bytes through `chunkByte`. When the segments are well formed and disjoint and lie below the
stack (`SegsOk`, checked by computation for a given executable), every byte the executor takes
from the program is the byte of the entry state's memory (`known_entry`).
-/

namespace RV64.User.Env.SymExec

open RV64.User

/-- the segments do not overlap -/
def segsDisjoint : List Elf.SegLayout → Bool
  | [] => true
  | d :: ds => ds.all (fun e => d.region.hi ≤ e.lo || e.region.hi ≤ d.lo) && segsDisjoint ds

def segOk (n : Nat) (d : Elf.SegLayout) : Bool :=
  d.fileLo ≤ d.fileHi && d.fileHi ≤ n && d.lo + (d.fileHi - d.fileLo) ≤ d.region.hi &&
    d.region.hi ≤ stackTop - stackSize

/-- What the loader guarantees of the layout, in a form checked by computation. -/
def SegsOk (n : Nat) (L : Elf.Layout) : Bool := L.segs.all (segOk n) && segsDisjoint L.segs

theorem get!_eq (b : ByteArray) (i : Nat) (h : i < b.size) : b.get! i = b[i] := by
  cases b with
  | mk a =>
    simp only [ByteArray.size] at h
    simp only [ByteArray.get!]
    rw [getElem!_pos a i h]; rfl

theorem get!_extract (b : ByteArray) (s e i : Nat) (h : i < (b.extract s e).size) :
    (b.extract s e).get! i = b.get! (s + i) := by
  rw [get!_eq _ _ h, get!_eq _ _ (ByteArray.getElem_extract_aux h), ByteArray.getElem_extract]

/-- the image's segment list, as `Image.ofLayout` builds it -/
def imgSeg (b : ByteArray) (d : Elf.SegLayout) : Nat × ByteArray × Region :=
  (d.lo, b.extract d.fileLo d.fileHi, d.region)

theorem find_none (b : ByteArray) (n : Nat) (hb : b.size = n) (a : Nat) :
    ∀ ds : List Elf.SegLayout, (∀ e ∈ ds, segOk n e = true) →
      (∀ e ∈ ds, ¬ (e.lo ≤ a ∧ a < e.region.hi)) →
      (ds.map (imgSeg b)).find? (fun (lo, bs, _) => lo ≤ a && a < lo + bs.size) = none
  | [], _, _ => rfl
  | e :: es, hok, hout => by
    have he := hok e (List.mem_cons_self ..)
    simp only [segOk, Bool.and_eq_true, decide_eq_true_eq] at he
    have hno := hout e (List.mem_cons_self ..)
    simp only [List.map_cons, List.find?_cons, imgSeg, ByteArray.size_extract, hb]
    have hm : Min.min e.fileHi n ≤ e.fileHi := Nat.min_le_left e.fileHi n
    have : (decide (e.lo ≤ a) && decide (a < e.lo + (Min.min e.fileHi n - e.fileLo))) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases x1 : e.lo ≤ a
      · right; intro x2; exact hno ⟨x1, by omega⟩
      · left; exact x1
    rw [this]
    exact find_none b n hb a es (fun x hx => hok x (List.mem_cons_of_mem _ hx))
      (fun x hx => hout x (List.mem_cons_of_mem _ hx))

theorem find_seg (b : ByteArray) (n : Nat) (hb : b.size = n) (a : Nat) :
    ∀ ds : List Elf.SegLayout, (∀ e ∈ ds, segOk n e = true) → segsDisjoint ds = true →
      ∀ d, ds.find? (fun d => decide (d.lo ≤ a) && decide (a < d.region.hi)) = some d →
      (ds.map (imgSeg b)).find? (fun (lo, bs, _) => lo ≤ a && a < lo + bs.size) =
        if a - d.lo < d.fileHi - d.fileLo then some (imgSeg b d) else none
  | [], _, _, d, h => by cases h
  | e :: es, hok, hdis, d, h => by
    have he := hok e (List.mem_cons_self ..)
    simp only [segOk, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [segsDisjoint, Bool.and_eq_true, List.all_eq_true] at hdis
    simp only [List.find?_cons] at h
    simp only [List.map_cons, List.find?_cons, imgSeg, ByteArray.size_extract, hb]
    have hmin : Min.min e.fileHi n = e.fileHi := Nat.min_eq_left he.1.1.2
    rw [hmin]
    by_cases hin : e.lo ≤ a ∧ a < e.region.hi
    · have h1 : (decide (e.lo ≤ a) && decide (a < e.region.hi)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hin
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      by_cases hf : a - e.lo < e.fileHi - e.fileLo
      · have h2 : (decide (e.lo ≤ a) && decide (a < e.lo + (e.fileHi - e.fileLo))) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [h2]; simp [hf, imgSeg]
      · have h2 : (decide (e.lo ≤ a) && decide (a < e.lo + (e.fileHi - e.fileLo))) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [h2]
        simp only [hf, if_false]
        refine find_none b n hb a es (fun x hx => hok x (List.mem_cons_of_mem _ hx)) ?_
        intro x hx hx'
        have := hdis.1 x hx
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        omega
    · have h1 : (decide (e.lo ≤ a) && decide (a < e.region.hi)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [h1] at h
      dsimp only at h
      have h2 : (decide (e.lo ≤ a) && decide (a < e.lo + (e.fileHi - e.fileLo))) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [h2]
      dsimp only
      exact find_seg b n hb a es (fun x hx => hok x (List.mem_cons_of_mem _ hx)) hdis.2 d h

/-- The bytes the executor reads from the program are those of the image. -/
theorem image_mem (cs : List Nat) (n : Nat) (L : Elf.Layout) (hL : SegsOk n L = true)
    (a : BitVec 64) (v : UInt8) (h : layoutByte cs n L a.toNat = some v) :
    (Image.ofLayout L (bytesOfChunks cs n)).mem a = v.toBitVec := by
  simp only [SegsOk, Bool.and_eq_true, List.all_eq_true] at hL
  unfold layoutByte at h
  split at h
  · rename_i d hd
    cases h
    have hmem := List.mem_of_find?_eq_some hd
    have hok := hL.1 d hmem
    simp only [segOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hpd := List.find?_some hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpd
    have hf := find_seg (bytesOfChunks cs n) n (bytesOfChunks_size cs n) a.toNat L.segs hL.1 hL.2 d hd
    simp only [Image.mem, Image.ofLayout]
    rw [show (L.segs.map fun d => (d.lo, (bytesOfChunks cs n).extract d.fileLo d.fileHi, d.region)) =
      L.segs.map (imgSeg (bytesOfChunks cs n)) from rfl, hf]
    by_cases hlt : a.toNat - d.lo < d.fileHi - d.fileLo
    · simp only [hlt, if_true, imgSeg]
      rw [get!_extract _ _ _ _ (by simp [bytesOfChunks_size]; omega), bytesOfChunks_get!]
    · simp [hlt]
  · cases h

theorem setX_mem' (s : State) (r : BitVec 5) (v : BitVec 64) : (s.setX r v).mem = s.mem := by
  unfold State.setX; split <;> rfl

theorem known_entry (cs : List Nat) (n : Nat) (L : Elf.Layout) (hL : SegsOk n L = true)
    (wi : WorldInput) (c : Choices) (hv : wi.Valid) :
    Known (Prog.ofLayout cs n L) (entryState (Image.ofLayout L (bytesOfChunks cs n)) wi c).mem := by
  intro a v h
  have him := image_mem cs n L hL a v h
  -- the byte lies in a segment, below the stack
  have hlow : a.toNat < stackTop - stackSize := by
    simp only [SegsOk, Bool.and_eq_true, List.all_eq_true] at hL
    simp only [Prog.ofLayout, layoutByte] at h
    split at h
    · rename_i d hd
      have hok := hL.1 d (List.mem_of_find?_eq_some hd)
      simp only [segOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      have := List.find?_some hd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      omega
    · cases h
  have hsp := (initialStack_sp (Image.ofLayout L (bytesOfChunks cs n)) wi c hv).1
  simp only [entryState, setX_mem', State.init]
  have : ¬ ((initialStack (Image.ofLayout L (bytesOfChunks cs n)) wi c).1 ≤ a.toNat) := by
    simp only [stackTop, stackSize] at hlow hsp; omega
  simp [this, him]

end RV64.User.Env.SymExec
