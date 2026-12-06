"""mkhex.py ELF NAME CSNS GROUP: the proof that the obligation's hex for ELF is the chunked file CSNS.cs."""
import sys
elf, name, csns, G = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
bs = open(elf, 'rb').read()
h = bs.hex()
parts = [h[i:i + 128] for i in range(0, len(h), 128)]
groups = [parts[i:i + G] for i in range(0, len(parts), G)]
f = f'(chunkByte {csns}.cs {csns}.csSize)'
out = []
off = 0
for k, g in enumerate(groups):
    body = ",\n    ".join(f'"{p}"' for p in g)
    out.append(f'def {name}G{k} : List String :=\n  [{body}]\n')
    end = off + sum(len(p) // 2 for p in g)
    out.append(f'theorem {name}g{k} : hexEnd {f} {off} {name}G{k} = some {end} := by decide +kernel\n')
    off = end
assert off == len(bs)
allg = ' ++ '.join(f'{name}G{k}' for k in range(len(groups)))
rest = ",\n    ".join(f'"{p}"' for p in parts[1:])
term = f'{name}g0'
for k in range(1, len(groups)):
    term = f'(hexEnd_append_some {term} {name}g{k})'
out.append(f'theorem {name}Hc : hexEnd {f} 0 ({allg}) = some {csns}.csSize :=\n  {term}\n')
print('\n'.join(out))
