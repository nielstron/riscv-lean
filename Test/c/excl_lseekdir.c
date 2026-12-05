/* lseek with SEEK_END on a directory: excluded (E4); SibylFS gives EOVERFLOW, Linux depends on
   the file system (tmpfs EINVAL, ext4 success) */
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

int main(void) {
  int fd = open(".", O_RDONLY | O_DIRECTORY);
  printf("%ld\n", (long)lseek(fd, 0, SEEK_END));
  return 0;
}
