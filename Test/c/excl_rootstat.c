/* stat of the root of the tree: excluded (E5); SibylFS gives the root link count 1, Linux 2 */
#include <stdio.h>
#include <sys/stat.h>

int main(void) {
  struct stat st;
  printf("%d\n", stat(".", &st));
  printf("%lu\n", (unsigned long)st.st_nlink);
  return 0;
}
