# Inside the sibylfs-check image: run `agree` on every trace under /suite, one process each (a
# crash or a timeout is reported for that trace and the rest go on). Arguments go to `agree`.
ulimit -s unlimited
cd /suite
find . -name "*.trace" | sort | while read f; do
  timeout 120 /home/opam/sibylfs_src/fs_test/agree "$@" "$f" || echo "((file $f)(error \"agree exit $?\"))"
done
