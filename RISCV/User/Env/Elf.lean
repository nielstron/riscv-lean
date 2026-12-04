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

def u (b : ByteArray) (off size : Nat) : Except String Nat :=
  if off + size ≤ b.size then
    pure <| (List.range size).foldl (fun acc i => acc + (b.get! (off + i)).toNat * 2 ^ (8 * i)) 0
  else throw s!"truncated at {off}"

structure Phdr where
  type : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat

def phdr (b : ByteArray) (at_ : Nat) : Except String Phdr := do
  let f (o n : Nat) := u b (at_ + o) n
  pure { type := ← f elf64_phdr_p_type_off elf64_phdr_p_type_size,
         flags := ← f elf64_phdr_p_flags_off elf64_phdr_p_flags_size,
         offset := ← f elf64_phdr_p_offset_off elf64_phdr_p_offset_size,
         vaddr := ← f elf64_phdr_p_vaddr_off elf64_phdr_p_vaddr_size,
         filesz := ← f elf64_phdr_p_filesz_off elf64_phdr_p_filesz_size,
         memsz := ← f elf64_phdr_p_memsz_off elf64_phdr_p_memsz_size }

def pageDown (n : Nat) : Nat := n / pageSize * pageSize
def pageUp (n : Nat) : Nat := (n + pageSize - 1) / pageSize * pageSize

/-- The bytes and region of one `PT_LOAD` segment. -/
def segment (b : ByteArray) (p : Phdr) : Except String (Nat × ByteArray × Region) := do
  if p.filesz > p.memsz then throw "segment with p_filesz > p_memsz"
  if p.offset % pageSize != p.vaddr % pageSize then throw "segment offset not congruent to its address"
  if p.offset + p.filesz > b.size then throw "segment beyond the end of the file"
  let lo := pageDown p.vaddr
  let hi := pageUp (p.vaddr + p.memsz)
  if hi ≥ 2 ^ 64 || p.memsz = 0 then throw "empty or too large segment"
  let fileLo := pageDown p.offset
  -- without bss the last page is file-backed; with bss, memory after the file part is zero
  let fileHi := if p.memsz = p.filesz then Nat.min b.size (fileLo + (hi - lo)) else p.offset + p.filesz
  let bytes := b.extract fileLo fileHi
  pure (lo, bytes, ⟨lo, hi, p.flags &&& PF_R != 0, p.flags &&& PF_W != 0, p.flags &&& PF_X != 0⟩)

end Elf

open Elf in
def Image.ofElf (b : ByteArray) : Except String Image := do
  unless b.size ≥ elf64_hdr_size && b.get! 0 == 0x7f && b.get! 1 == 0x45 && b.get! 2 == 0x4c &&
      b.get! 3 == 0x46 do throw "not an ELF file"
  unless (b.get! EI_CLASS).toNat = ELFCLASS64 do throw "not ELFCLASS64"
  unless (b.get! EI_DATA).toNat = ELFDATA2LSB do throw "not little-endian"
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
  for (lo, _, r) in segs do
    for (lo', _, r') in segs do
      if lo < lo' && r.hi > lo' then throw "PT_LOAD segments share a page"
      if lo = lo' && r != r' then throw "PT_LOAD segments share a page"
  let phdrAddr := loads.findSome? fun p =>
    if p.offset ≤ phoff && phoff + phnum * phent ≤ p.offset + p.filesz then
      some (p.vaddr + (phoff - p.offset)) else none
  pure { segments := segs, entry,
         phdr := phdrAddr.getD 0, phent, phnum := if phdrAddr.isSome then phnum else 0 }

/-- Load an executable from a file. -/
def Image.loadElf (path : System.FilePath) : IO Image := do
  match Image.ofElf (← IO.FS.readBinFile path) with
  | .ok img => pure img
  | .error e => throw (IO.userError s!"{path}: {e}")

end RV64.User.Env
