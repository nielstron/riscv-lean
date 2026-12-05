# Linux side of the differential test on a real riscv64 kernel: qemu-system-riscv64 boots Debian's
# riscv64 kernel with an initramfs (busybox and python3 from Debian's riscv64 packages, unpacked
# without running any of their scripts) that runs the cases natively and prints the results on the
# serial console. Unlike scripts/linuxdiff (qemu user mode), no system call is translated.
# Build from scripts/: docker build -f linuxvm/Dockerfile .
FROM debian@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
ARG KERNEL=linux-image-6.12.118+deb13-riscv64
ARG PY=3.13.5-2+deb13u5
RUN dpkg --add-architecture riscv64 && apt-get update && apt-get install -y --no-install-recommends \
      qemu-system-misc=1:10.0.13+ds-0+deb13u1 opensbi=1.6-1 python3-minimal=3.13.5-1 cpio \
    && mkdir /debs && cd /debs && apt-get download \
      $KERNEL:riscv64 busybox-static:riscv64=1:1.37.0-6+b9 \
      python3.13-minimal:riscv64=$PY libpython3.13-minimal:riscv64=$PY libpython3.13-stdlib:riscv64=$PY \
      libc6:riscv64 zlib1g:riscv64 libexpat1:riscv64 libffi8:riscv64 \
    && mkdir /guest && for d in *.deb; do dpkg-deb -x "$d" /guest; done \
    && k=$(ls /guest/boot/vmlinu[xz]-*) && (gzip -dc "$k" > /vmlinux 2>/dev/null || cp "$k" /vmlinux) && cp /guest/boot/config-* /kernel-config \
    && rm -rf /guest/boot /guest/usr/lib/modules /guest/usr/share/doc /guest/usr/share/man /guest/lib/modules \
    && ln -s usr/bin /guest/bin && ln -s usr/lib /guest/lib && ln -s usr/sbin /guest/sbin \
    && cd / && rm -rf /debs /var/lib/apt/lists/*
COPY linuxvm/init /guest/init
COPY linuxdiff/run.py /guest/run.py
COPY linuxvm/boot.py /boot.py
RUN chmod 755 /guest/init
ENTRYPOINT ["python3", "-I", "/boot.py"]
