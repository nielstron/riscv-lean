import sys, re
"""assemble.py ELF_LEAN OUT_TXT NAME > proof: the per-binary proof that the executable exits 0."""
elf, out, ns = sys.argv[1], sys.argv[2], sys.argv[3]
ch = open(elf).read()
ch = re.sub(r'def \w+Elf', 'def cs', ch); ch = re.sub(r'def \w+Size', 'def csSize', ch)
lines = open(out).read().split('\n')
keep, last = [], None
skip = False
for l in lines:
    if l.startswith(('first stop', 'loop ok', 'to the', 'call:', 'exit:')): continue
    if l.startswith('-- LAST'): last = l.split()[2:]; continue
    keep.append(l)
body = '\n'.join(keep)
# the entry state literal is `entrySState L` itself
i = body.index('def a0 : SState :=\n')
j = min(x for x in (body.find('\ndef ', i + 5), body.find('\ntheorem', i + 5)) if x >= 0)
body = body[:i] + 'def a0 : SState := entrySState L\n' + body[j:]
a_last, b_last, c_last = last
a_th = re.findall(r'theorem (a_ok\d+)', body)
b_th = re.findall(r'theorem (b_ok\d+)', body)
c_th = re.findall(r'theorem (c_ok\d+)', body)
def chain(ths, h):
    s = ''
    for t in ths:
        s += f'''  refine (Reaches.sym {h} {t}).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, {h}⟩
'''
    return s
proof = f'''namespace {ns}
open RV64.User RV64.User.Env RV64.User.Env.SymExec

{ch}

def loopHead (ss0 : SState) : SState :=
  {{ ss0 with
    regs := (ss0.regs.set 11 (strJ.addK 1)).set 15 (Term.ofRef (.var 7)),
    mem := ⟨ss0.reg 13, 8, Term.ofRef (.var 8)⟩ :: (dedup ss0.mem).tail,
    vi := argvVi,
    rf := [(strJ, stackTop - 2 ^ 22, stackTop - 1)] }}

{body}

theorem hlay : Elf.layout ⟨chunkByte cs csSize, csSize⟩ = .ok L := hL ▸ layout_eq (by decide +kernel)
theorem hseg : SegsOk csSize L = true := by decide +kernel
theorem hwf0 : (entrySState L).wf = true := by decide +kernel
def F0 : List (Nat × Term) :=
  [(6, Term.const 0), (7, {a_last}.reg 15), (8, ((dedup {a_last}.mem).head?.map (·.val)).getD (Term.const 0))]
theorem hreset : resetOk {a_last} ssH F0 = true := by decide +kernel
theorem hloop : argvLoopOk P ssH = true := by decide +kernel
theorem hvi : ssH.vi = argvVi := by decide +kernel
theorem hrf : ssH.rf = [(strJ, stackTop - 2 ^ 22, stackTop - 1)] := by decide +kernel
theorem tT : isEcall P {b_last} = true := by decide +kernel
theorem t17 : {b_last}.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_set_tid_address) := by decide +kernel
theorem tav : {b_last}.avoids [({b_last}.vi.length, Term.const 0)] = true := by decide +kernel
theorem twf : {b_last}.afterCall.wf = true := by decide +kernel
theorem xT : isEcall P {c_last} = true := by decide +kernel
theorem x17 : {c_last}.reg 17 = Term.const (BitVec.ofNat 64 LinuxAbi.SYS_exit_group) := by decide +kernel
theorem x10 : {c_last}.reg 10 = Term.const 0 := by decide +kernel

/-- The executable exits with status 0, writing nothing and leaving the file system as it was,
on every valid input and for all choices of the environment. -/
theorem exits (wi : WorldInput) (hv : wi.Valid) (c : Choices) :
    ∃ k wd, runImage (Image.ofElfChunks cs csSize) wi c k = .done wd (.exit 0) "exit_group" ∧
      wd.os = (initWorld (Image.ofElfChunks cs csSize) wi).os ∧
      wd.out = (initWorld (Image.ofElfChunks cs csSize) wi).out ∧
      wd.err = (initWorld (Image.ofElfChunks cs csSize) wi).err := by
  rw [image_ofElfChunks hlay]
  have h := start_sym (cs := cs) (n := csSize) (L := L) (c := c) hseg hwf0 hv
  suffices R : Reaches c (entryState (imgOf cs csSize L) wi c) (initWorld (imgOf cs csSize L) wi) entryChoices
      (startMem (imgOf cs csSize L) wi c) (fun s w p M =>
        (∀ fuel, runIO (fuel + 1) s w c p M = .done w (.exit 0) "exit_group") ∧
        w.os = (initWorld (imgOf cs csSize L) wi).os ∧ w.out = (initWorld (imgOf cs csSize L) wi).out ∧
        w.err = (initWorld (imgOf cs csSize L) wi).err) by
    obtain ⟨n, s', w', p', M', e, hd, hos, hout, herr⟩ := R
    exact ⟨1 + n, w', by rw [runImage_eq, e 1, hd 0], hos, hout, herr⟩
{chain(a_th, 'h')}  have hinv := argv_reset (u6 := Term.const 0) (u7 := {a_last}.reg 15)
    (u8 := ((dedup {a_last}.mem).head?.map (·.val)).getD (Term.const 0)) (j := 0) hv rfl (fun _ _ => rfl) h
    (Nat.zero_le _) (by simp) hreset hvi hrf
  refine (argv_loop hv hloop _ 0 _ _ _ _ rfl hinv).trans ?_
  rintro _ _ _ _ ⟨rfl, rfl, _, h⟩
  rw [hE] at h
{chain(b_th, 'h')}  refine (Reaches.tid h (symStep_of_isEcall tT) t17 tav twf).trans ?_
  rintro _ _ _ _ ⟨hos, hout, herr, _, h⟩
{chain(c_th, 'h')}  exact Reaches.refl ⟨fun fuel => exit_done h (symStep_of_isEcall xT) x17 x10 fuel, hos, hout, herr⟩

end {ns}
'''
print(proof)
