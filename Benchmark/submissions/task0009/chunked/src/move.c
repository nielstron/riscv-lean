/* Submission: as the baseline, but copies "in" 64 bytes at a time through a buffer on the stack. */
#include <fcntl.h>
#include <unistd.h>

int main(void) {
  int in = open("in", O_RDONLY);
  if (in < 0)
    return 1;
  int out = open("out", O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (out < 0) {
    close(in);
    return 2;
  }
  unsigned char buf[64];
  ssize_t r;
  while ((r = read(in, buf, sizeof buf)) > 0)
    if (write(out, buf, r) != r) {
      close(in);
      close(out);
      return 3;
    }
  close(in);
  close(out);
  if (r < 0)
    return 4;
  if (unlink("in") < 0)
    return 5;
  return 0;
}
