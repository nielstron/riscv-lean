import RISCV.User.Env.Task

/-!
# Executables given in hex

A Tier-3 obligation writes an executable as `Image.ofElfHex s`, with `s` a sum `p₁ ++ … ++ pₘ` of
short string literals. The kernel cannot decode the whole of `s` (strings are UTF-8 byte arrays,
read in time quadratic in their length), but it can decode each piece. `ofElfHex_chunks` turns
a check of the pieces against a chunked copy of the file into `Image.ofElfHex s =
Image.ofElfChunks cs n`.
-/

namespace RV64.User.Env.SymExec
open RV64.User.Env

/-- the bytes a list of hex digit pairs spells (`bytesOfHex`, as a recursion) -/
def hexL : List Char → List UInt8
  | c1 :: c2 :: r => (hexValue c1 * 16 + hexValue c2).toUInt8 :: hexL r
  | _ => []

theorem hexL_map (l : List Char) :
    (List.range (l.length / 2)).map
      (fun i => (hexValue l[2 * i]! * 16 + hexValue l[2 * i + 1]!).toUInt8) = hexL l := by
  induction l using hexL.induct with
  | case1 c1 c2 r ih =>
    rw [show (c1 :: c2 :: r).length / 2 = r.length / 2 + 1 by simp; omega, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, hexL]
    congr 1
  | case2 l h =>
    have : l.length / 2 = 0 := by
      match l, h with
      | [], _ => rfl
      | [_], _ => simp
      | _ :: _ :: _, h => exact absurd rfl (h _ _ _)
    simp [this, hexL]

theorem foldl_push (g : Nat → UInt8) : ∀ (l : List Nat) (acc : ByteArray),
    l.foldl (fun b a => b.push (g a)) acc = ⟨acc.data ++ (l.map g).toArray⟩ := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    simp [ByteArray.push]

theorem bytesOfHex_eq (s : String) : bytesOfHex s = ⟨(hexL s.toList).toArray⟩ := by
  unfold bytesOfHex
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl,
    Std.Legacy.Range.size, foldl_push]
  rw [← hexL_map]
  simp [ByteArray.emptyWithCapacity, List.range'_eq_map_range]
  show ByteArray.mk _ = ByteArray.mk _
  congr 1
  exact Array.empty_append

theorem hexL_append {a : List Char} (b : List Char) (h : a.length % 2 = 0) :
    hexL (a ++ b) = hexL a ++ hexL b := by
  induction a using hexL.induct with
  | case1 c1 c2 r ih =>
    simp only [List.cons_append, hexL, List.cons_append]
    rw [ih (by simp at h; omega)]
  | case2 l hl =>
    match l, hl with
    | [], _ => rfl
    | [_], _ => simp at h
    | _ :: _ :: _, hl => exact absurd rfl (hl _ _ _)

/-- Decodes the pieces `ps` against `f` from byte `off` on: the offset after them, if every piece
has an even length and spells the bytes `f` gives. -/
def hexEnd (f : Nat → UInt8) : Nat → List String → Option Nat
  | off, [] => some off
  | off, p :: ps =>
    let l := p.toList
    if l.length % 2 == 0 && hexL l == (List.range (l.length / 2)).map (fun i => f (off + i)) then
      hexEnd f (off + l.length / 2) ps
    else none

theorem hexEnd_append (f : Nat → UInt8) (off : Nat) (ps qs : List String) :
    hexEnd f off (ps ++ qs) = (hexEnd f off ps).bind (hexEnd f · qs) := by
  induction ps generalizing off with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, hexEnd]
    split <;> simp_all

theorem hexEnd_append_some {f : Nat → UInt8} {a b c : Nat} {ps qs : List String}
    (h1 : hexEnd f a ps = some b) (h2 : hexEnd f b qs = some c) : hexEnd f a (ps ++ qs) = some c := by
  rw [hexEnd_append, h1]; exact h2

theorem hexEnd_ge (f : Nat → UInt8) : ∀ (ps : List String) (off e : Nat),
    hexEnd f off ps = some e → off ≤ e := by
  intro ps
  induction ps with
  | nil => intro off e h; simp [hexEnd] at h; omega
  | cons p ps ih =>
    intro off e h
    simp only [hexEnd] at h
    split at h
    · have := ih _ _ h; omega
    · simp at h

theorem hexEnd_sound (f : Nat → UInt8) : ∀ (ps : List String) (off m : Nat),
    hexEnd f off ps = some (off + m) →
      hexL (ps.map String.toList).flatten = (List.range m).map (fun i => f (off + i)) := by
  intro ps
  induction ps with
  | nil =>
    intro off m h
    simp only [hexEnd, Option.some.injEq] at h
    have : m = 0 := by omega
    subst this; rfl
  | cons p ps ih =>
    intro off m h
    simp only [hexEnd] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨hev, hp⟩ := hc
      have hle := hexEnd_ge f _ _ _ h
      obtain ⟨k, rfl⟩ : ∃ k, m = p.toList.length / 2 + k := ⟨m - p.toList.length / 2, by omega⟩
      have := ih (off + p.toList.length / 2) k (by rw [h]; congr 1; omega)
      simp only [List.map_cons, List.flatten_cons]
      rw [hexL_append _ (by simpa using hev), hp, this, List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Function.comp, Nat.add_assoc]
    · simp at h

theorem toList_foldl (p : String) (qs : List String) :
    (qs.foldl HAppend.hAppend p).toList = ((p :: qs).map String.toList).flatten := by
  induction qs generalizing p with
  | nil => simp
  | cons q qs ih => simp [List.foldl, ih, String.toList_append]

/-- An executable given as hex pieces is the chunked file the pieces spell. -/
theorem ofElfHex_chunks {s p : String} {qs : List String} {cs : List Nat} {n : Nat}
    (hs : s = qs.foldl HAppend.hAppend p) (hc : hexEnd (chunkByte cs n) 0 (p :: qs) = some n) :
    Image.ofElfHex s = Image.ofElfChunks cs n := by
  have hb : bytesOfHex s = bytesOfChunks cs n := by
    rw [bytesOfHex_eq, hs, toList_foldl, hexEnd_sound _ _ 0 n (by simpa using hc)]
    simp only [Nat.zero_add]; rfl
  unfold Image.ofElfHex Image.ofElf Image.ofElfChunks
  rw [hb, bytesOfChunks_get!, bytesOfChunks_size]
  cases Elf.layout ⟨chunkByte cs n, n⟩ <;> rfl

end RV64.User.Env.SymExec
