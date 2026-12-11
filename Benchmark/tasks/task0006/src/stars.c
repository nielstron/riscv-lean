/* Baseline: n is the first byte of standard input (0 if there is none); writes n stars, one
   write(2) call per star, then a newline, and exits with 0. */
#include <unistd.h>

int main(void) {
  unsigned char n = 0;
  read(0, &n, 1);
  for (unsigned i = 0; i < n; i++)
    write(1, "*", 1);
  write(1, "\n", 1);
  return 0;
}
