/* lstat of a symbolic link: excluded (E6); SibylFS makes every link owned by uid 0, Linux by its
   creator */
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

int main(void) {
  struct stat st;
  symlink("target", "link");
  printf("%d\n", lstat("link", &st));
  printf("%u\n", (unsigned)st.st_uid);
  return 0;
}
