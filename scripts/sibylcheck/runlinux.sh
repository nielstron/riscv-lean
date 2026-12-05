# Inside the sibylfs-check image, as root: run every script of the suite (/suite) on the Linux
# file system mounted at /fs with SibylFS's executor (posix_trace, a temporary root per script),
# check the resulting trace with SibylFS's checker (-arch linux --root, as fs_test does), and keep
# every trace in /out. Prints one line per script: accepted, rejected, or failed (the executor).
ulimit -s unlimited
B=/home/opam/sibylfs_src/fs_test
cd /suite
mkdir -p /out
find . -name "*.trace" | sort | while read f; do
  t=/out/$(echo "$f" | sed 's|^\./||; s|/|__|g')
  if ! timeout 120 $B/posix_trace -arch linux -tmp /fs -o "$t" "$f" > /dev/null 2>&1 || [ ! -s "$t" ]; then
    echo "failed $f"; continue
  fi
  timeout 300 $B/fs_test_check -arch linux --root "$t" > "$t.check" 2>&1
  if grep -q '^# trace accepted' "$t.check"; then echo "accepted $f"; rm -f "$t.check"
  else echo "rejected $f"; fi
done
