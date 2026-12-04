/* rmdir of a path ending in "." : excluded (E3); Linux gives EINVAL, SibylFS removes d */
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

int main(void) {
  mkdir("d", 0755);
  printf("%d\n", rmdir("d/."));
  return 0;
}
