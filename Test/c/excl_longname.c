/* open of a name longer than NAME_MAX: excluded (E7); SibylFS looks it up (ENOENT), Linux gives
   ENAMETOOLONG */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>

int main(void) {
  static char p[NAME_MAX + 2];
  memset(p, 'b', NAME_MAX + 1);
  errno = 0;
  int r = open(p, O_RDONLY);
  printf("%d %d\n", r, errno);
  return 0;
}
