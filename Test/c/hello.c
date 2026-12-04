/* stdout through stdio, argv and the exit status */
#include <stdio.h>

int main(int argc, char **argv) {
  printf("hello from %s, argc %d\n", argc > 0 ? argv[0] : "?", argc);
  return 3;
}
