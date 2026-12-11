/* The patch page, after everything else (so it gets a program header of its own), at a page
   boundary, with fixed offsets: the jump at 0x2 reaches stub_base (0x10) or stub_opt (0x110). */
SECTIONS {
  .patch ALIGN(4096) : {
    KEEP(*(.patch.slot))
    . = ADDR(.patch) + 0x10;
    KEEP(*(.patch.stub_base))
    KEEP(*(.patch.base))
    . = ADDR(.patch) + 0x110;
    KEEP(*(.patch.stub_opt))
    KEEP(*(.patch.opt))
    . = ADDR(.patch) + 0x1000;
  }
} INSERT AFTER .bss;
