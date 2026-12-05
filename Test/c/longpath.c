/* Path length limit: a path of PATH_MAX - 1 bytes is read, one of PATH_MAX bytes fails with
   ENAMETOOLONG. (A name longer than NAME_MAX is excluded: excl_longname.c.) */
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>

static char p[PATH_MAX + 1];

static void try(int n) {
  /* "a/a/.../a": short components, n bytes in all */
  for (int i = 0; i < n; i++) p[i] = (i % 2) ? '/' : 'a';
  if (p[n - 1] == '/') p[n - 1] = 'a';
  p[n] = 0;
  errno = 0;
  int r = open(p, O_RDONLY);
  printf("%d: %d %d\n", n, r, errno);
}

int main(void) {
  try(PATH_MAX - 1);
  try(PATH_MAX);
  return 0;
}
