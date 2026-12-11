/* Baseline: opens the file "in" and adds up its bytes, one read(2) of one byte at a time; exits
   with the sum modulo 256. Exits with 255 if "in" cannot be opened and with 254 if a read fails
   (for example when "in" is a directory). */
#include <fcntl.h>
#include <unistd.h>

int main(void) {
  int fd = open("in", O_RDONLY);
  if (fd < 0)
    return 255;
  unsigned char c, s = 0;
  ssize_t r;
  while ((r = read(fd, &c, 1)) > 0)
    s += c;
  close(fd);
  return r < 0 ? 254 : s;
}
