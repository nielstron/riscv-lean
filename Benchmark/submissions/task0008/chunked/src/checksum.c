/* Submission: as the baseline, but reads "in" 64 bytes at a time into a buffer on the stack and
   adds up each chunk. */
#include <fcntl.h>
#include <unistd.h>

int main(void) {
  int fd = open("in", O_RDONLY);
  if (fd < 0)
    return 255;
  unsigned char buf[64], s = 0;
  ssize_t r;
  while ((r = read(fd, buf, sizeof buf)) > 0)
    for (ssize_t i = 0; i < r; i++)
      s += buf[i];
  close(fd);
  return r < 0 ? 254 : s;
}
