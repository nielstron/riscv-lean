# Linux side of the differential test: qemu user-mode emulation of riscv64 on a pinned Debian.
# The guest's system calls are translated by qemu and executed by the host Linux kernel.
FROM debian@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
RUN apt-get update && apt-get install -y --no-install-recommends \
      qemu-user=1:10.0.13+ds-0+deb13u1 python3-minimal=3.13.5-1 \
    && rm -rf /var/lib/apt/lists/*
COPY run.py /run.py
ENTRYPOINT ["python3", "-I", "/run.py"]
