# The original SibylFS checker (fs_test_check), built from the SibylFS sources the Lean port was
# translated from, with the toolchain those sources build with: OCaml 4.02.3 and the SibylFS fork
# of Lem (opam package sibylfs-lem 0.4.0, from opam's archive of retired packages).
# Build from scripts/sibylcheck with the SibylFS source tree (third_party/sibylfs_src at the pinned
# commit) as the named context `sibylfs`:
#   docker build --build-context sibylfs=../../../third_party/sibylfs_src -t sibylfs-check .
FROM ocaml/opam@sha256:aad20f659e5ef6f7bcef70699d72b51e1336cec7533a358c97fa14c857f7e4c2
# Debian 10 is retired: its packages are on archive.debian.org
RUN echo 'deb http://archive.debian.org/debian buster main' | sudo tee /etc/apt/sources.list >/dev/null \
    && sudo rm -f /etc/apt/sources.list.d/* \
    && sudo apt-get -o Acquire::Check-Valid-Until=false update \
    && sudo apt-get install -y --no-install-recommends pkg-config m4 libffi-dev \
    && sudo rm -rf /var/lib/apt/lists/*
RUN opam repo add --set-default archive \
      git+https://github.com/ocaml/opam-repository-archive#7a7bf634fe8cf55b84f98866ad69441f2023f6b6 2>/dev/null \
    || opam repo add --set-default archive git+https://github.com/ocaml/opam-repository-archive
RUN opam update && opam install -y sibylfs-lem.0.4.0 && opam install -y --deps-only sibylfs.0.5.0
COPY --chown=opam:opam --from=sibylfs . /home/opam/sibylfs_src
WORKDIR /home/opam/sibylfs_src
RUN L=$(opam var lib)/sibylfs-lem \
    && printf 'lem=%s\nLEMLIB=%s\nEXTRACTDIR=%s\ncppo=cppo\nDISABLE_BYTE=true\nexport lem LEMLIB EXTRACTDIR cppo DISABLE_BYTE\n' \
         "$(opam var bin)/lem" "$L/library" "$L" > config.sh \
    && eval $(opam env) && make -C fs_spec && make -C fs_test lib/fs_check_lib.cmxa fs_test_check fs_test_posix
COPY --chown=opam:opam agree.ml fs_test/agree.ml
RUN eval $(opam env) && make -C fs_test agree
COPY --chown=opam:opam posix_trace.sed /tmp/posix_trace.sed
RUN sed -f /tmp/posix_trace.sed fs_test/posix.ml > fs_test/posix_trace.ml \
    && ! cmp -s fs_test/posix.ml fs_test/posix_trace.ml \
    && eval $(opam env) && make -C fs_test posix_trace
