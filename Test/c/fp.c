/* floating point through printf: arithmetic, sqrt, conversions, rounding of output */
#include <math.h>
#include <stdio.h>

int main(void) {
  double s = 0;
  for (int i = 1; i <= 2000; i++) s += 1.0 / ((double)i * i);
  printf("%.15f %.15f\n", s, sqrt(6 * s));
  float f = 1.0f / 3.0f;
  printf("%a %g %e %d\n", (double)f, (double)f * 3, 1e300 * 1e10, (int)-2.7);
  return 0;
}
