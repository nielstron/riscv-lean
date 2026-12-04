/* read numbers from stdin, sort them, print them with a checksum: malloc, realloc and stdio */
#include <stdio.h>
#include <stdlib.h>

static int cmp(const void *a, const void *b) {
  long x = *(const long *)a, y = *(const long *)b;
  return (x > y) - (x < y);
}

int main(void) {
  size_t n = 0, cap = 4;
  long *v = malloc(cap * sizeof *v), x;
  while (scanf("%ld", &x) == 1) {
    if (n == cap) v = realloc(v, (cap *= 2) * sizeof *v);
    v[n++] = x;
  }
  qsort(v, n, sizeof *v, cmp);
  unsigned long h = 1469598103934665603ul;
  for (size_t i = 0; i < n; i++) {
    printf("%ld\n", v[i]);
    h = (h ^ (unsigned long)v[i]) * 1099511628211ul;
  }
  printf("n=%zu hash=%016lx\n", n, h);
  free(v);
  return n == 0;
}
