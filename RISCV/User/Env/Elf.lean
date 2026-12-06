import RISCV.User.Env.Run

/-!
# Loading an ELF executable

`Image.ofElf` turns a statically linked, non-position-independent riscv64 executable into an
`Image`, the way Linux's `load_elf_binary` (`fs/binfmt_elf.c`) maps it:

* every `PT_LOAD` segment is mapped page by page: the region runs from the page of `p_vaddr` to the
  page end after `p_vaddr + p_memsz`, with the permissions of `p_flags`;
* the region's first page holds the file's bytes from the page of `p_offset` (so the bytes before
  `p_vaddr` in that page are file bytes, as with `mmap` of the file); the file part ends at
  `p_offset + p_filesz`; from there to `p_memsz` (the bss) and to the end of the page, memory is
  zero. For a segment without bss, Linux maps the rest of the last page from the file; the model
  maps it from the file as well, up to the end of the file;
* the program headers are found in memory through the segment that contains `e_phoff`
  (`AT_PHDR`).

Everything else is refused with a reason: other classes, byte orders and machines, `ET_DYN`
(position-independent or dynamically linked), `PT_INTERP`, segments that share a page, and
offsets that are not congruent to their addresses modulo the page size.

Field offsets and constants come from `LinuxAbi` (generated from `linux/elf.h`).
-/

namespace RV64.User.Env

open LinuxAbi

namespace Elf

/-- The file's bytes, read through `get` (`size` bytes; reads at or beyond `size` are never made).
The loader only reads the file through this, so that the same layout can be computed from a
`ByteArray` (when running) or from a description of the bytes that Lean's kernel evaluates
quickly (`bytesOfChunks`, in proofs). -/
structure Src where
  get : Nat → UInt8
  size : Nat

def u (b : Src) (off size : Nat) : Except String Nat :=
  if off + size ≤ b.size then
    pure <| (List.range size).foldl (fun acc i => acc + (b.get (off + i)).toNat * 2 ^ (8 * i)) 0
  else throw s!"truncated at {off}"

structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat

def phdr (b : Src) (at_ : Nat) : Except String Phdr := do
  let f (o n : Nat) := u b (at_ + o) n
  pure { type := ← f elf64_phdr_p_type_off elf64_phdr_p_type_size,
         flags := ← f elf64_phdr_p_flags_off elf64_phdr_p_flags_size,
         offset := ← f elf64_phdr_p_offset_off elf64_phdr_p_offset_size,
         vaddr := ← f elf64_phdr_p_vaddr_off elf64_phdr_p_vaddr_size,
         filesz := ← f elf64_phdr_p_filesz_off elf64_phdr_p_filesz_size,
         memsz := ← f elf64_phdr_p_memsz_off elf64_phdr_p_memsz_size }

def pageDown (n : Nat) : Nat := n / pageSize * pageSize
def pageUp (n : Nat) : Nat := (n + pageSize - 1) / pageSize * pageSize

/-- Where a `PT_LOAD` segment goes: its region starts at `lo` and holds the file's bytes
`[fileLo, fileHi)` from there on. -/
structure SegLayout where
  lo : Nat
  fileLo : Nat
  fileHi : Nat
  region : Region
  deriving DecidableEq, Repr

/-- The layout of one `PT_LOAD` segment. -/
def segment (b : Src) (p : Phdr) : Except String SegLayout := do
  if p.filesz > p.memsz then throw "segment with p_filesz > p_memsz"
  if p.offset % pageSize != p.vaddr % pageSize then throw "segment offset not congruent to its address"
  if p.offset + p.filesz > b.size then throw "segment beyond the end of the file"
  let lo := pageDown p.vaddr
  let hi := pageUp (p.vaddr + p.memsz)
  if hi ≥ 2 ^ 64 || p.memsz = 0 then throw "empty or too large segment"
  let fileLo := pageDown p.offset
  -- without bss the last page is file-backed; with bss, memory after the file part is zero
  let fileHi := if p.memsz = p.filesz then Nat.min b.size (fileLo + (hi - lo)) else p.offset + p.filesz
  pure ⟨lo, fileLo, fileHi, ⟨lo, hi, p.flags &&& PF_R != 0, p.flags &&& PF_W != 0, p.flags &&& PF_X != 0⟩⟩

/-- Everything the loader takes from the file except the segments' bytes. -/
structure Layout where
  segs : List SegLayout
  entry : Nat
  phdr : Nat
  phent : Nat
  phnum : Nat
  deriving DecidableEq, Repr

def layout (b : Src) : Except String Layout := do
  unless b.size ≥ elf64_hdr_size && b.get 0 == 0x7f && b.get 1 == 0x45 && b.get 2 == 0x4c &&
      b.get 3 == 0x46 do throw "not an ELF file"
  unless (b.get EI_CLASS).toNat = ELFCLASS64 do throw "not ELFCLASS64"
  unless (b.get EI_DATA).toNat = ELFDATA2LSB do throw "not little-endian"
  let f (o n : Nat) := u b o n
  let type ← f elf64_hdr_e_type_off elf64_hdr_e_type_size
  unless (← f elf64_hdr_e_machine_off elf64_hdr_e_machine_size) = EM_RISCV do throw "not RISC-V"
  if type = ET_DYN then throw "ET_DYN: position-independent or dynamically linked executables are not supported"
  unless type = ET_EXEC do throw s!"ELF type {type} is not an executable"
  let entry ← f elf64_hdr_e_entry_off elf64_hdr_e_entry_size
  let phoff ← f elf64_hdr_e_phoff_off elf64_hdr_e_phoff_size
  let phent ← f elf64_hdr_e_phentsize_off elf64_hdr_e_phentsize_size
  let phnum ← f elf64_hdr_e_phnum_off elf64_hdr_e_phnum_size
  unless phent = elf64_phdr_size do throw "unexpected e_phentsize"
  let phdrs ← (List.range phnum).mapM fun i => Elf.phdr b (phoff + i * phent)
  if phdrs.any (·.type = PT_INTERP) then throw "PT_INTERP: dynamically linked executables are not supported"
  let loads := phdrs.filter (·.type = PT_LOAD)
  if loads.isEmpty then throw "no PT_LOAD segment"
  let segs ← loads.mapM (segment b)
  -- no two segments may share a page
  for s in segs do
    for s' in segs do
      if s.lo < s'.lo && s.region.hi > s'.lo then throw "PT_LOAD segments share a page"
      if s.lo = s'.lo && s.region != s'.region then throw "PT_LOAD segments share a page"
  let phdrAddr := loads.findSome? fun p =>
    if p.offset ≤ phoff && phoff + phnum * phent ≤ p.offset + p.filesz then
      some (p.vaddr + (phoff - p.offset)) else none
  pure { segs, entry, phdr := phdrAddr.getD 0, phent, phnum := if phdrAddr.isSome then phnum else 0 }

end Elf

/-- The image of a layout, with the segments' bytes taken from `b`. -/
def Image.ofLayout (L : Elf.Layout) (b : ByteArray) : Image :=
  { segments := L.segs.map fun d => (d.lo, b.extract d.fileLo d.fileHi, d.region),
    entry := L.entry, phdr := L.phdr, phent := L.phent, phnum := L.phnum }

def Image.ofElf (b : ByteArray) : Except String Image :=
  (Elf.layout ⟨b.get!, b.size⟩).map (Image.ofLayout · b)

/-! ## Executables written as numbers

Proofs about a whole executable read it as a list of numbers, each holding 256 bytes of the file in
little-endian order. Lean's kernel computes with such numbers natively, while the strings and byte
arrays it would otherwise have to unfold are lists to it: reading the program's bytes in a proof
would take time quadratic in the size of the file. (`SymExec/Hex.lean` relates an obligation's
`Image.ofElfHex` to this form, piece by piece.) -/

/-- Byte `i` of the `n`-byte file `cs` (zero from `n` on, as `ByteArray.get!` reads). -/
def chunkByte (cs : List Nat) (n i : Nat) : UInt8 :=
  if i < n then ((cs.getD (i / 256) 0 >>> (8 * (i % 256))) % 256).toUInt8 else 0

/-- The `n` bytes of the file `cs`. -/
def bytesOfChunks (cs : List Nat) (n : Nat) : ByteArray :=
  ⟨((List.range n).map (chunkByte cs n)).toArray⟩

/-- The image of the `n`-byte executable `cs`: `Image.ofElf (bytesOfChunks cs n)`
(`ofElfChunks_eq`), with its layout read through `chunkByte`. The benchmark loads every
executable before stating an obligation about it, so the fallback (no segments) is never the
image of a task's program. -/
def Image.ofElfChunks (cs : List Nat) (n : Nat) : Image :=
  match Elf.layout ⟨chunkByte cs n, n⟩ with
  | .ok L => Image.ofLayout L (bytesOfChunks cs n)
  | .error _ => { segments := [], entry := 0 }

theorem bytesOfChunks_size (cs : List Nat) (n : Nat) : (bytesOfChunks cs n).size = n := by
  simp [bytesOfChunks, ByteArray.size]

theorem bytesOfChunks_get! (cs : List Nat) (n : Nat) : (bytesOfChunks cs n).get! = chunkByte cs n := by
  funext i
  by_cases h : i < n
  · simp [bytesOfChunks, ByteArray.get!, h]
  · simp [bytesOfChunks, ByteArray.get!, h, chunkByte]
    rfl

theorem ofElfChunks_eq (cs : List Nat) (n : Nat) :
    Image.ofElf (bytesOfChunks cs n) = .ok (Image.ofElfChunks cs n) ∨
      ∃ e, Image.ofElf (bytesOfChunks cs n) = .error e := by
  unfold Image.ofElf Image.ofElfChunks
  rw [bytesOfChunks_get!, bytesOfChunks_size]
  cases Elf.layout ⟨chunkByte cs n, n⟩ with
  | ok L => left; rfl
  | error e => right; exact ⟨e, rfl⟩

/-- Load an executable from a file. -/
def Image.loadElf (path : System.FilePath) : IO Image := do
  match Image.ofElf (← IO.FS.readBinFile path) with
  | .ok img => pure img
  | .error e => throw (IO.userError s!"{path}: {e}")

end RV64.User.Env
