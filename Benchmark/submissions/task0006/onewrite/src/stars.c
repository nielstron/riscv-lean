/* Submission: the same output with one write(2) call. The n stars and the newline are put in a
   buffer on the stack, which is written at once (a write to standard output is never short). */
#include <unistd.h>

int main(void) {
  unsigned char n = 0;
  char buf[257];
  read(0, &n, 1);
  for (unsigned i = 0; i < n; i++)
    buf[i] = '*';
  buf[n] = '\n';
  write(1, buf, n + 1);
  return 0;
}
