# Shared proof library for the Tier-3 ladder (Benchmark/submissions/*)

Lean modules and tools that several submissions' proofs use. `check.py` reads one `proof.lean`
per submission, so a task's `make_proof.py` inlines what it needs with `tools/lean_modules.py`
(`bundle`). Nothing here is imported by the framework, and the proofs of task0006–0009 do not use
it (they keep their own copies).

## Lean modules (`lean/`, dependency order; import names for development builds)

| module | import | what |
|---|---|---|
| `Bits.lean` | `CommonBits` | bytes of a loaded word (`readLE8_byte`), musl's word-at-a-time zero-byte test (`hasZero_iff`, `hasZero_readLE_iff`), gcc's division by 10 (`mulhu_div10`, `digit_of_div10`) |
| `Fs.lean` | `CommonFs` | SibylFS outcomes of a call (`callOut`, `sibyl_callOut`, `Solo`, `outcomes_eq`), `open_outcome`/`openOs`, initial tables (`I0`, `InitTables`), `close`, `read` of a directory (`EISDIR`), `unlink_outcome`, `errno_bound` (from task0009) |
| `Sys.lean` | `CommonSys` | `retVal`/`CallR`/`callR`/`obs`; system calls from the registers: `fsCmd_step`, C strings (`CStr`, `readCString_eq`), `doSyscall_openat`/`unlinkat`/`read_file`/`read_dir`/`close`/`write_file`/`tid` (from task0009) |
| `Sym.lean` | `CommonSym` | the same at the level of symbolic states: `Reaches.ecall`, `Sym.afterCallIn`/`retK`/`retT`, `Sym.readFile`/`readDir`/`close`/`writeFile`, `Agree` (from task0009; `readFile`/`readDir` are still stated for fd 3) |
| `Start.lean` | `CommonStart` | musl start-up to the first call after `set_tid_address` (`to_open`), `exit_doneT`/`exit_const`, `Ends`, constant strings (`Sym.cstr`), path calls (`Sym.openat`, `Sym.unlinkat`), error-return facts, `envFitsX` (from task0009) |
| `Write.lean` | `CommonWrite` | `write(1, a1, a2)` with a symbolic count (`Reaches.writeN`), the bytes of a memory window (`evalMem_filter`) (from task0006) |
| `Call.lean` | `CommonCall` | **calls with a summary** (new): `Sym.ret` (a `ret` to a symbolic `ra`), `CallPost` (what a callee guarantees: return address, callee-saved registers, memory unchanged outside windows relative to the entry registers, constant post entries), `Rel.call` (the caller's state after the call, checked by `callOk`) |
| `Heads.lean` | `CommonHeads` | loop heads and calls through summaries (new): `headS` (a fresh start: register `r` is variable `r` but for overrides), `Sym.rebase` for a program already restricted, `Sym.byCases` (an undecided branch), `Sym.addAl`, `atom_load`; **`Sym.callVia`** (a call: the caller at the callee's entry restarts as the callee's entry state `entryF`, a summary from there gives the caller after the return) |
| `Strlen.lean` | `CommonStrlen` | **musl's `strlen`, proven** (new): `StrlenFacts` (what the executor computes in one executable's `strlen`, filled by `tools/summaries.lean` and checked by the kernel in ~2 s), `strlen_summary` (from its entry with a string of `n` bytes at `a0` in `[lo, hi)`: returns `n`, keeps all registers but `a0`–`a5` and memory), `Sym.callStrlen` (the same for a caller) |

`rel/` is not part of this library (another task's files).

## Tools (`tools/`)

* `lean_modules.py`: `COMMON_MODULES`; `dev_build(modules, olean_dir)` compiles modules with
  `lean -o` so each can `import` the earlier ones (the shared oleans go to `common/.work/olean`;
  `python3 tools/lean_modules.py` builds them); `bundle(out, header, modules)` writes a
  `proof.lean`: the SymExec library, the shared modules, then the task's modules, without
  `import` lines; `chunks(elf_bytes)` gives the `cs`/`csSize` form of an executable.
* `genlib.lean`: generator helpers (not part of proofs) for the executor runs a task's
  `emit.lean` prints: `mkHead`/`fixHead`/`headF` (loop heads for `Rel.rebase`), `roOf`,
  `segs`/`runP` (kernel-checked run segments), `rebaseWhy`, `stepsTo`, `report` (from task0009).
* `summaries.lean`: generator for the summaries' facts: `emitStrlen PP ro roS addr lo hi name` prints
  the runs of `strlen` between its heads and a `StrlenFacts` instance, and reports (`-- report:`)
  every check it needs, so a failure shows before Lean does.
* `lean_modules.run_generator(imports, parts, olean)`: runs a generator file against the shared
  dev oleans and returns its output.

Use from a task (see `task0010/bufread/tools/make_proof.py`): generate `StrlenFacts` for the
executable (its `strlen` address from the symbol table), and at each call site generate
`rebaseOk … K (slE a lo hi) (entryF K)` and `callOk ro K slSaved [] [] ret`, then
`Sym.callStrlen`.
