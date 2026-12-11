/* Baseline: n is the first byte of standard input (0 if there is none); creates (or truncates) the
   file "out" and writes n stars into it, one write call per star. Exits with 1 if "out" cannot be
   opened, 0 otherwise. */
#include <fcntl.h>
#include <unistd.h>

int main(void) {
  unsigned char n = 0;
  read(0, &n, 1);
  int fd = open("out", O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0)
    return 1;
  for (unsigned i = 0; i < n; i++)
    write(fd, "*", 1);
  close(fd);
  return 0;
}
