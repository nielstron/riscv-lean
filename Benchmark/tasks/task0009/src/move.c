/* Baseline: moves the file "in" to "out" by copying it one byte at a time, then removing "in".
   Exits with 1 if "in" cannot be opened, 2 if "out" cannot be opened, 3 if a write fails, 4 if a
   read fails (for example when "in" is a directory) and 5 if "in" cannot be removed. */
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
  unsigned char c;
  ssize_t r;
  while ((r = read(in, &c, 1)) > 0)
    if (write(out, &c, 1) != 1) {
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
