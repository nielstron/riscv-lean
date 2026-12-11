/* Submission: the same file, written with a single write call: n stars from a stack buffer that
   holds 255 of them. The model's write to a regular file writes everything it is given (SibylFS's
   deterministic write), so no retry loop is needed; a failing write is ignored, as in the
   baseline. */
#include <fcntl.h>
#include <string.h>
#include <unistd.h>

int main(void) {
  unsigned char n = 0;
  read(0, &n, 1);
  int fd = open("out", O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0)
    return 1;
  char buf[255];
  memset(buf, '*', sizeof buf);
  write(fd, buf, n);
  close(fd);
  return 0;
}
