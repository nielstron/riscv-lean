/* open with O_CREAT|O_DIRECTORY: excluded (E2); Linux 6.4+ gives EINVAL, SibylFS creates a file */
#include <fcntl.h>
#include <stdio.h>

int main(void) {
  printf("%d\n", open("x", O_CREAT | O_DIRECTORY | O_RDONLY, 0644));
  return 0;
}
