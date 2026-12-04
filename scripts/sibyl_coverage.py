#!/usr/bin/env python3
"""Port coverage for the SibylFS translation (RISCV/User/Env/Sibyl).

Lists every top-level definition (`let`, `type`, `val`-less `let rec`, `and`) in the SibylFS Lem
sources and reports which ones have no `-- SibylFS <file>:<line>` reference in the Lean port.
Definitions inside `#ifndef aspect_perms` / `#else` branches are skipped, and so are the
definitions in `EXCLUDED` below (each with the reason).

Usage: scripts/sibyl_coverage.py [path/to/sibylfs_src/fs_spec/src]
"""
import os, re, sys, glob

SRC = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
    os.path.dirname(__file__), '../../third_party/sibylfs_src/fs_spec/src')
FILES = ['t_fs_prelude.lem', 't_list_array.lem', 't_fs_spec.lem_cppo', 't_dir_heap.lem_cppo']
LEAN = glob.glob(os.path.join(os.path.dirname(__file__), '../RISCV/User/Env/Sibyl/*.lean'))

# top-level indentation: column 0 in the plain Lem files, 2 inside the modules of the cppo files
INDENT = {'t_fs_prelude.lem': '', 't_list_array.lem': ''}
def def_re(f):
    return re.compile('^' + INDENT.get(f, '  ') + r"(?:let(?: rec)?|type|and)\s+([a-z_][A-Za-z0-9_']*)")

def defs(path):
    DEF = def_re(os.path.basename(path))
    out, skip, stack = [], False, []
    for n, line in enumerate(open(path, encoding='utf-8', errors='replace'), 1):
        s = line.strip()
        if s.startswith('#if'):
            stack.append(skip); skip = skip or (s.startswith('#ifndef aspect_perms'))
            continue
        if s.startswith('#else'):
            skip = (not skip) if stack and not stack[-1] else skip; continue
        if s.startswith('#endif'):
            skip = stack.pop() if stack else False; continue
        if skip or s.startswith('(*'):
            continue
        m = DEF.match(line)
        if m:
            out.append((n, m.group(1)))
    return out

# Deliberately not ported: (file, name) -> reason.
EXCLUDED = {
    ('t_fs_prelude.lem', 'set_from_finset'): 'conversion to Lem sets; only used in lemmas',
    ('t_fs_prelude.lem', 'finset_from_set'): 'conversion from Lem sets; only used in lemmas',
    ('t_fs_prelude.lem', 'finset_equal'): 'set equality; only used in lemmas',
    ('t_fs_prelude.lem', 'map_from_fmap'): 'conversion to Lem maps; only used in lemmas',
    ('t_fs_prelude.lem', 'inline'): 'Lem inline pragma',
    ('t_list_array.lem', 'inline'): 'Lem inline pragma',
    ('t_fs_spec.lem_cppo', 'inline'): 'Lem inline pragma',
    ('t_fs_spec.lem_cppo', 'ty_filename'): 'type alias of string; unused by the spec',
    ('t_fs_spec.lem_cppo', 'error_or_valueEqual'): 'Eq instance; DecidableEq is derived',
    ('t_fs_spec.lem_cppo', 'dest_dir_ref_entry'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'dest_file_ref_entry'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'wf_ty_realpath'): 'well-formedness predicate, coverage:unused',
    ('t_fs_spec.lem_cppo', 'ignore_j5f'): 'dummy type (Lem issue #174)',
    ('t_fs_spec.lem_cppo', 'sexp_of_fmap'): 'OCaml s-expression printing',
    ('t_fs_spec.lem_cppo', 'dest_Normal_state'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'dest_Error_state'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'dest_Special_state'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'monad_state_shallow_eq'): 'OCaml physical equality (see Monad.lean)',
    ('t_fs_spec.lem_cppo', 'dest_OS_normal'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'dest_OS_special'): 'partial destructor; unused by the spec',
    ('t_fs_spec.lem_cppo', 'non_exec'): 'non-executable predicate for a Lem termination lemma',
    ('t_fs_spec.lem_cppo', 'nl'): 'local let in process_path, mis-indented in the source',
    ('t_fs_spec.lem_cppo', 'dest_fsmonad'): 'structure field of fsmonad (Monad.lean)',
    ('t_dir_heap.lem_cppo', 'sexp_of_fmap'): 'OCaml s-expression printing',
    ('t_dir_heap.lem_cppo', 'dh_mdir'): 'marshalling for the OCaml harness, coverage:unused',
    ('t_dir_heap.lem_cppo', 'dh_mdir_of_dir'): 'marshalling, coverage:unused',
    ('t_dir_heap.lem_cppo', 'dh_dir_of_mdir'): 'marshalling, coverage:unused',
    ('t_dir_heap.lem_cppo', 'marshal_value_of_dhs'): 'marshalling, coverage:unused',
    ('t_dir_heap.lem_cppo', 'dhs_of_marshal_value'): 'marshalling, coverage:unused',
}

refs = set()
for p in LEAN:
    for m in re.finditer(r'SibylFS ([a-z_.]+):(\d+)', open(p).read()):
        refs.add((m.group(1), int(m.group(2))))

total = missing = excluded = 0
for f in FILES:
    for n, name in defs(os.path.join(SRC, f)):
        total += 1
        if (f, name) in EXCLUDED:
            excluded += 1
        elif (f, n) not in refs:
            missing += 1
            print(f'{f}:{n} {name}')
print(f'-- {total} definitions: {total - missing - excluded} ported, {excluded} excluded, '
      f'{missing} missing (listed above)')
sys.exit(1 if missing else 0)
