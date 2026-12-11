/* hex2 without branches: both nibbles side by side in one word (SWAR). Adding 6 to a nibble
   carries into bit 4 exactly when it is 10 or more; that bit, times 39, moves the digit from
   '0' + 10 = ':' up to 'a'. */
__attribute__((section(".patch.opt")))
unsigned long hex2_opt(unsigned long c) {
  unsigned long x = ((c >> 4) & 0xf) | ((c & 0xf) << 8);
  unsigned long m = ((x + 0x0606) >> 4) & 0x0101;
  return x + 0x3030 + m * 39;
}
