// Allocation of many sizes with musl's mallocng: small, medium and large blocks, reallocation and
// freeing (large blocks are mmapped by malloc and munmapped by free; none is reallocated, which
// would need mremap), each filled and checked. With brk refused (a small brk limit), mallocng takes its
// fallback: it reserves its metadata area with mmap(PROT_NONE) and opens it with mprotect.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
  enum { N = 300 };
  static unsigned char *p[N];
  static size_t n[N];
  unsigned long sum = 0;
  for (int i = 0; i < N; i++) {
    n[i] = (i % 58 == 0) ? 140000 + i : (i % 3 == 0) ? 3000 + 13 * i : 1 + i % 97;
    p[i] = malloc(n[i]);
    if (!p[i]) { printf("malloc %d failed\n", i); return 1; }
    memset(p[i], i & 255, n[i]);
  }
  for (int i = 0; i < N; i += 2) { free(p[i]); p[i] = 0; }
  for (int i = 1; i < N; i += 4) {
    p[i] = realloc(p[i], n[i] * 2 + 5);
    if (!p[i]) { printf("realloc %d failed\n", i); return 1; }
    memset(p[i] + n[i], 0x5a, n[i] + 5);
    n[i] = n[i] * 2 + 5;
  }
  for (int i = 0; i < N; i++)
    if (p[i]) {
      for (size_t j = 0; j < n[i]; j += 61) sum = sum * 31 + p[i][j];
      free(p[i]);
    }
  printf("checksum %lu\n", sum);
  return 0;
}
