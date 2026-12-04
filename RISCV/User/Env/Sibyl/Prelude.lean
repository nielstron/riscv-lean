/-
Translated from SibylFS, https://github.com/sibylfs/sibylfs_src, commit 30675bc.
Original copyright and license (LICENSE.txt of SibylFS):

  Copyright (c) 2013, 2014, 2015, Tom Ridge, David Sheets, Thomas Tuerk,
  Andrea Giugliano (as part of the SibylFS project)

  Permission to use, copy, modify, and/or distribute this software for
  any purpose with or without fee is hereby granted, provided that the
  above copyright notice and this permission notice appear in all
  copies.

  THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL
  WARRANTIES WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED
  WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE
  AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL
  DAMAGES OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR
  PROFITS, WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER
  TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR
  PERFORMANCE OF THIS SOFTWARE.
-/

/-!
# SibylFS prelude: finite sets, finite maps, byte arrays

Translation of `fs_spec/src/t_fs_prelude.lem` and `fs_spec/src/t_list_array.lem`.

Representation choices (the same as SibylFS's own OCaml extraction):

* `finset 'a` is a list that may contain duplicates. Membership is list membership. All set
  operations keep the list order that the Lem/OCaml definitions produce, so that the order in
  which nondeterministic outcomes are listed is the same as in the original checker.
* `fmap 'k 'v` (a Lem `map`, i.e. an ordered map) is an association list kept sorted by key.
* Lem `string` and `T_list_array.t` (OCaml strings, i.e. byte strings) are `List UInt8`.
-/

namespace RV64.User.Env.Sibyl

/-- Lem/OCaml byte string. -/
abbrev LStr := List UInt8

/-- Byte string of an ASCII literal. -/
def lstr (s : String) : LStr := s.toUTF8.toList

/-! ## Miscellaneous (`t_fs_prelude.lem:11-40`) -/

-- SibylFS t_fs_prelude.lem:20
def removeDuplicatesByAux {α} (eq : α → α → Bool) : List α → List α → List α
  | acc, [] => acc.reverse
  | acc, x :: xs =>
    let acc' := if acc.any (eq x) then acc else x :: acc
    removeDuplicatesByAux eq acc' xs

-- SibylFS t_fs_prelude.lem:29
def removeDuplicatesBy {α} (eq : α → α → Bool) (l : List α) : List α :=
  removeDuplicatesByAux eq [] l

-- SibylFS t_fs_prelude.lem:37
def removeDuplicates {α} [BEq α] (l : List α) : List α := removeDuplicatesBy (· == ·) l

/-! ## Finite sets (`t_fs_prelude.lem:44-190`) -/

/-- `finset 'a` (`t_fs_prelude.lem:61`). -/
-- SibylFS t_fs_prelude.lem:61
abbrev Finset (α : Type) := List α

-- SibylFS t_fs_prelude.lem:72
def finset_from_list {α} (l : List α) : Finset α := l
def list_from_finset {α} (s : Finset α) : List α := s

-- SibylFS t_fs_prelude.lem:115
def finset_empty {α} (_ : Unit := ()) : Finset α := []
-- SibylFS t_fs_prelude.lem:119
def finset_is_empty {α} (s : Finset α) : Bool := s.isEmpty
-- SibylFS t_fs_prelude.lem:123
def finset_insert {α} (e : α) (s : Finset α) : Finset α := e :: s
-- SibylFS t_fs_prelude.lem:127
def finset_singleton {α} (x : α) : Finset α := [x]
-- SibylFS t_fs_prelude.lem:131 (`reverseAppend s1 s2` = `rev s1 ++ s2`)
def finset_union {α} (s1 s2 : Finset α) : Finset α := s1.reverse ++ s2
-- SibylFS t_fs_prelude.lem:135
def finset_bigunion {α} (s : Finset (Finset α)) : Finset α :=
  s.foldl (fun l s => s.reverse ++ l) []
-- SibylFS t_fs_prelude.lem:138 (`reverseMap`)
def finset_image {α β} (f : α → β) (s : Finset α) : Finset β := (s.map f).reverse
-- SibylFS t_fs_prelude.lem:143
def finset_bigunion_image {α β} (f : α → Finset β) (s : Finset α) : Finset β :=
  s.foldl (fun l x => (f x).reverse ++ l) []
-- SibylFS t_fs_prelude.lem:149
def finset_filter {α} (p : α → Bool) (s : Finset α) : Finset α :=
  s.foldl (fun l x => if p x then x :: l else l) []
-- SibylFS t_fs_prelude.lem:154
def finset_partition {α} (p : α → Bool) (s : Finset α) : Finset α × Finset α :=
  s.partition p
-- SibylFS t_fs_prelude.lem:160
def finset_any {α} (p : α → Bool) (s : Finset α) : Bool := s.any p
-- SibylFS t_fs_prelude.lem:163
def finset_all {α} (p : α → Bool) (s : Finset α) : Bool := s.all p
-- SibylFS t_fs_prelude.lem:171
def distinct_list_from_finset_by {α} (eq : α → α → Bool) (fs : Finset α) : List α :=
  removeDuplicatesBy eq fs
-- SibylFS t_fs_prelude.lem:179
def distinct_list_from_finset {α} [BEq α] (fs : Finset α) : List α :=
  distinct_list_from_finset_by (· == ·) fs
-- SibylFS t_fs_prelude.lem:186
def finset_size_by {α} (eq : α → α → Bool) (fs : Finset α) : Nat :=
  (distinct_list_from_finset_by eq fs).length
-- SibylFS t_fs_prelude.lem:189
def finset_size {α} [BEq α] (fs : Finset α) : Nat := finset_size_by (· == ·) fs
-- SibylFS t_fs_prelude.lem:195
def finset_mem {α} [BEq α] (e : α) (s : Finset α) : Bool := s.contains e
-- SibylFS t_fs_prelude.lem:192
def finset_memBy {α} (eq : α → α → Bool) (e : α) (s : Finset α) : Bool := s.any (eq e)
-- SibylFS t_fs_prelude.lem:157 (Lem `List_extra.head` fails on `[]`; callers never pass `[]`)
def finset_choose {α} [Inhabited α] (s : Finset α) : α := s.headD default
-- SibylFS t_fs_prelude.lem:205
def finset_cleanup {α} (eq : α → α → Bool) (fs : Finset α) : Finset α :=
  distinct_list_from_finset_by eq fs

/-! ## Finite maps (`t_fs_prelude.lem:222-290`)

A Lem `map` is an ordered map. We keep the bindings sorted by key (ascending) and free of
duplicate keys, so `fmap_bindings` yields them in key order as Lem's `Map.toSet` does. -/

/-- `fmap 'k 'v` (`t_fs_prelude.lem:228`). -/
-- SibylFS t_fs_prelude.lem:228
structure Fmap (κ ν : Type) where
  bindings : List (κ × ν)
deriving Inhabited

section Fmap
variable {κ ν : Type} [Ord κ]

-- SibylFS t_fs_prelude.lem:250
def fmap_empty (_ : Unit := ()) : Fmap κ ν := ⟨[]⟩

private def fmapInsert (k : κ) (v : ν) : List (κ × ν) → List (κ × ν)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    match compare k k' with
    | .lt => (k, v) :: (k', v') :: rest
    | .eq => (k, v) :: rest
    | .gt => (k', v') :: fmapInsert k v rest

-- SibylFS t_fs_prelude.lem:253
def fmap_update (m : Fmap κ ν) (kv : κ × ν) : Fmap κ ν := ⟨fmapInsert kv.1 kv.2 m.bindings⟩
-- SibylFS t_fs_prelude.lem:256
def fmap_remove (m : Fmap κ ν) (a : κ) : Fmap κ ν :=
  ⟨m.bindings.filter (fun p => compare p.1 a != .eq)⟩
-- SibylFS t_fs_prelude.lem:259
def fmap_update_option (m : Fmap κ ν) : κ × Option ν → Fmap κ ν
  | (k, none) => fmap_remove m k
  | (k, some v) => fmap_update m (k, v)
-- SibylFS t_fs_prelude.lem:264
def fmap_from_list (l : List (κ × ν)) : Fmap κ ν :=
  l.foldl (fun m kv => fmap_update m kv) (fmap_empty ())
-- SibylFS t_fs_prelude.lem:267
def fmap_lookup (m : Fmap κ ν) (a : κ) : Option ν :=
  (m.bindings.find? (fun p => compare p.1 a == .eq)).map (·.2)
-- SibylFS t_fs_prelude.lem:270
def fmap_dom (m : Fmap κ ν) : Finset κ := m.bindings.map (·.1)
-- SibylFS t_fs_prelude.lem:273
def fmap_in_dom (k : κ) (m : Fmap κ ν) : Bool := m.bindings.any (fun p => compare p.1 k == .eq)
-- SibylFS t_fs_prelude.lem:276
def fmap_bindings (m : Fmap κ ν) : List (κ × ν) := m.bindings
-- SibylFS t_fs_prelude.lem:279
def fmap_fold {ρ} (f : κ → ν → ρ → ρ) (m : Fmap κ ν) (v : ρ) : ρ :=
  m.bindings.foldl (fun acc p => f p.1 p.2 acc) v
-- SibylFS t_fs_prelude.lem:282
def fmap_size (m : Fmap κ ν) : Nat := m.bindings.length
-- SibylFS t_fs_prelude.lem:285
def fmap_map {ω} (f : ν → ω) (m : Fmap κ ν) : Fmap κ ω := ⟨m.bindings.map (fun p => (p.1, f p.2))⟩

end Fmap

/-! ## Byte arrays (`t_list_array.lem`) -/

namespace T_list_array

/-- `T_list_array.t` (`t_list_array.lem:7`). -/
-- SibylFS t_list_array.lem:7
abbrev t := List UInt8

-- SibylFS t_list_array.lem:51
def to_list (a : t) : List UInt8 := a
-- SibylFS t_list_array.lem:54
def of_list (l : List UInt8) : t := l
def of_string (s : LStr) : t := s
def to_string (a : t) : LStr := a
-- SibylFS t_list_array.lem:71
def dim (a : t) : Nat := a.length

-- SibylFS t_list_array.lem:80 ("NB this does not pad")
def char_list_sub (cs : List UInt8) (off len : Nat) : List UInt8 := (cs.drop off).take len

-- SibylFS t_list_array.lem:102
def sub (arr : t) (off len : Nat) : t := char_list_sub arr off len

-- SibylFS t_list_array.lem:123
def char_list_resize (cs : List UInt8) (n : Nat) : List UInt8 :=
  if n < cs.length then cs.take n else cs ++ List.replicate (n - cs.length) 0

-- SibylFS t_list_array.lem:141
def resize (arr : t) (n : Nat) : t := char_list_resize arr n

/-- `list_array_write (arr1,off1,len1) (arr0,off0)` (`t_list_array.lem:177`): copy `len1` bytes
of `arr1` from `off1` into `arr0` at `off0`, zero-extending `arr0` if needed. The Lem version
fails (`failwith`) when `off1+len1` exceeds `arr1`; callers never do that, and we return
`none` there. -/
-- SibylFS t_list_array.lem:177
def list_array_write (src : t × Nat × Nat) (dst : t × Nat) : Option t :=
  let (arr1, off1, len1) := src
  let (arr0, off0) := dst
  let bs0 := arr0
  let bs1 := arr1
  if bs1.length < off1 + len1 then none else
  let bs1 := char_list_sub bs1 off1 len1
  let final_length := max bs0.length (off0 + len1)
  let xbs0 := if bs0.length < final_length then char_list_resize bs0 final_length else bs0
  let p1 := off0
  let p2 := off0 + len1
  let xs := char_list_sub xbs0 0 p1
  let ys := bs1
  let zs := char_list_sub xbs0 p2 (final_length - p2)
  some (xs ++ ys ++ zs)

end T_list_array

end RV64.User.Env.Sibyl
