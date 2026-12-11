/* The two hex digits of the low byte of c: the high digit in bits 0-7, the low one in bits 8-15.
   One nibble at a time, with a comparison per nibble. */
__attribute__((section(".patch.base")))
unsigned long hex2_base(unsigned long c) {
  unsigned long hi = (c >> 4) & 15, lo = c & 15;
  hi = hi < 10 ? '0' + hi : 'a' - 10 + hi;
  lo = lo < 10 ? '0' + lo : 'a' - 10 + lo;
  return hi | lo << 8;
}
