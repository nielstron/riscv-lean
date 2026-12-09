/* Submission: the same sum in closed form, n (n + 1) / 2. */
#include <unistd.h>

int main(void) {
  unsigned char n = 0;
  read(0, &n, 1);
  return n * (n + 1) / 2;
}
