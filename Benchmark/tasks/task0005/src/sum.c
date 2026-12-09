/* Baseline: n is the first byte of standard input (0 if there is none); adds 1, 2, ..., n one at a
   time and exits with the sum (the exit status is its low 8 bits). */
#include <unistd.h>

int main(void) {
  unsigned char n = 0;
  read(0, &n, 1);
  unsigned s = 0;
  for (unsigned i = 1; i <= n; i++)
    s += i;
  return s;
}
