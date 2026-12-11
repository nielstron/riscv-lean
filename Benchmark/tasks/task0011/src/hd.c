/* hd: a hexdump filter. For each file named on the command line ("-" or no argument: standard
   input) it prints the bytes in lines of 16, as `hexdump -C` does:

     00000000  68 65 6c 6c 6f 0a                                 |hello.|
     00000006

   (offset, the bytes in hex in two groups of eight, the printable ones as text), then the length.
   A file that cannot be opened or read is reported on standard error, and the exit status is 1.

   The hex digits of a byte come from hex2 (patch.S), which is entered through a two-byte jump in
   an execute-only page: see patch.S. */
#include <stdio.h>
#include <string.h>

unsigned long hex2(unsigned long c);

static void line(unsigned long off, const unsigned char *b, int n) {
  printf("%08lx ", off);
  for (int i = 0; i < 16; i++) {
    if (i == 8) putchar(' ');
    putchar(' ');
    if (i < n) {
      unsigned long h = hex2(b[i]);
      putchar((int)(h & 0xff));
      putchar((int)((h >> 8) & 0xff));
    } else {
      putchar(' ');
      putchar(' ');
    }
  }
  fputs("  |", stdout);
  for (int i = 0; i < n; i++) putchar(b[i] >= 32 && b[i] < 127 ? b[i] : '.');
  fputs("|\n", stdout);
}

static int dump(FILE *f) {
  unsigned char b[16];
  unsigned long off = 0;
  int n = 0, c;
  while ((c = getc(f)) != EOF) {
    b[n++] = (unsigned char)c;
    if (n == 16) {
      line(off, b, n);
      off += 16;
      n = 0;
    }
  }
  if (n) {
    line(off, b, n);
    off += n;
  }
  printf("%08lx\n", off);
  return ferror(f) ? -1 : 0;
}

int main(int argc, char **argv) {
  int st = 0;
  if (argc < 2) return dump(stdin) ? 1 : 0;
  for (int i = 1; i < argc; i++) {
    FILE *f = strcmp(argv[i], "-") == 0 ? stdin : fopen(argv[i], "r");
    if (!f) {
      fprintf(stderr, "hd: %s: cannot open\n", argv[i]);
      st = 1;
      continue;
    }
    if (dump(f)) {
      fprintf(stderr, "hd: %s: read error\n", argv[i]);
      st = 1;
    }
    if (f != stdin) fclose(f);
  }
  return st;
}
