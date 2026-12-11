#!/usr/bin/env python3
"""print `def cs` / `def csSize` for an ELF (the chunked bytes the executor reads)"""
import sys
data = open(sys.argv[1], "rb").read()
cs = [int.from_bytes(data[i:i + 256], "little") for i in range(0, len(data), 256)]
print("def cs : List Nat :=\n  [" + ",\n   ".join(hex(c) for c in cs) + f"]\ndef csSize : Nat := {len(data)}\n")
