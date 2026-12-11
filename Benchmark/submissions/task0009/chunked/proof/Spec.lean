import T9Fs

/-!
# What `move` does

`moveSpec os k1 k2 kU` is the observation of a run of either program from the initial state `os`,
when the environment picks `k1` at the `open` of `in`, `k2` at the `open` of `out` and `kU` at the
`unlink` of `in`:

* an `open` that leaves the modeled scope ends the run (unsupported); one that fails ends it with
  status 1 (`in`) or 2 (`out`, after `close(in)`);
* `in` a directory: the first `read` fails (`EISDIR`): status 4, after closing both;
* `in` a regular file: its contents `C` are copied to `out`, both are closed (`osAt … |C|`), and
  `unlink("in")` ends the run: status 0, or 5 if it failed.

The two programs differ in how many calls the copy takes: `qOf cnt` is the position of the choice
the `unlink` reads, when every `read` asks for `cnt` bytes.
-/

namespace Benchmark.Task0009

open RV64.User RV64.User.Env RV64.User.Env.Sibyl RV64.User.Env.SysM

/-- the value `retEv` returns for a SibylFS result, if it returns one -/
def retVal : error_or_value ret_value → Option Int
  | .Value .RV_none => some 0
  | .Value (.RV_num n) => some n
  | .Value (.RV_file_perm p) => some (dest_file_perm p).toNat
  | .Value _ => none
  | .Error e => (errnoOf e).map fun n => -(n : Int)

/-- the outcome of a path call: the run stops (unsupported) with the state `os`, or the call
returns `v` with `os` -/
inductive CallR
  | stop (os : dh_os_state)
  | ret (v : Int) (os : dh_os_state)

/-- the outcome of the call `cmd` on `path` that the choice `k` picks -/
def callR (os : dh_os_state) (cmd : ty_os_command) (path : ByteSeq) (k : Nat) : CallR :=
  if (escape os cmd path).isSome then .stop os else
  match callOut os cmd k with
  | none => .stop os
  | some (ev, os1) => match retVal ev with
    | some v => .ret v os1
    | none => .stop os1

/-- the observation of a run that ends in `os` with `f` (and writes nothing to the streams) -/
def obs (os : dh_os_state) (f : Finish) : Observation := ⟨view os, [], [], f⟩

/-- process 1 with `in` closed, and with both closed -/
def pps2c : PPS := { pps2 with pps_fd_table := fmap_remove pps2.pps_fd_table (.FD 3) }

/-- the state after `close(3)` and `close(4)` -/
def closeBoth (os : dh_os_state) : dh_os_state := closeOs (closeOs os pps2 3) pps2c 4

/-- the end of the run once the file is copied: the `unlink` -/
def tailSpec (o3 : dh_os_state) (kU : Nat) : Observation :=
  match callR o3 cmdUnlink inPath kU with
  | .stop o => obs o (.unsupported LinuxAbi.SYS_unlinkat)
  | .ret v o4 => obs o4 (.exit (if v < 0 then 5 else 0))

/-- **What `move` does** -/
def moveSpec (os : dh_os_state) (k1 k2 kU : Nat) : Observation :=
  match callR os cmdIn inPath k1 with
  | .stop o => obs o (.unsupported LinuxAbi.SYS_openat)
  | .ret v o1 =>
    if v < 0 then obs o1 (.exit 1) else
    match callR o1 cmdOut outPath k2 with
    | .stop o => obs o (.unsupported LinuxAbi.SYS_openat)
    | .ret v2 o2 =>
      if v2 < 0 then obs (closeOs o2 pps1 3) (.exit 2) else
      match (fmap_lookup o2.oss_fid_table (.FID 1)).map (·.fids_entry),
          (fmap_lookup o2.oss_fid_table (.FID 2)).map (·.fids_entry) with
      | some (entry.File_ref_entry i), some (entry.File_ref_entry j) =>
        tailSpec (closeBoth (osAt os o2.oss_fs_state i j (cOf o2.oss_fs_state i).length)) kU
      | _, _ => obs (closeBoth o2) (.exit 4)

/-- the position of the choice the `unlink` reads, when the reads ask for `cnt` bytes -/
def qOf (cnt : Nat) (os : dh_os_state) (k1 k2 : Nat) : Nat :=
  match callR os cmdIn inPath k1 with
  | .stop _ => 22
  | .ret _ o1 =>
    match callR o1 cmdOut outPath k2 with
    | .stop _ => 22
    | .ret _ o2 =>
      match (fmap_lookup o2.oss_fid_table (.FID 1)).map (·.fids_entry) with
      | some (entry.File_ref_entry i) => 22 + 2 * (((cOf o2.oss_fs_state i).length + cnt - 1) / cnt)
      | _ => 22

theorem qOf_ge (cnt : Nat) (os : dh_os_state) (k1 k2 : Nat) : 22 ≤ qOf cnt os k1 k2 := by
  unfold qOf
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split <;> omega

end Benchmark.Task0009
