/*
  jfdct: the forward DCT of libjpeg (jfdctint.c, taken unmodified from TACLeBench) as a filter.

  Reads blocks of 64 8-bit samples (an 8x8 block, row by row) from stdin until fewer than 64
  bytes remain, and writes for each block its 64 DCT coefficients to stdout, as 32-bit
  little-endian integers (row by row). As in libjpeg's forward_DCT (jcdctmgr.c), each sample is
  centered by subtracting 128 before the transform. Trailing bytes that do not fill a block are
  ignored.
*/
#include <unistd.h>

#define main jfdctint_tacle_main
#include "jfdctint.c"
#undef main

/* read up to n bytes from stdin into p, as many as come before end of input */
static int read_full( unsigned char *p, int n )
{
  int got = 0;
  while ( got < n ) {
    ssize_t r = read( 0, p + got, n - got );
    if ( r <= 0 )
      break;
    got += r;
  }
  return got;
}

int main( void )
{
  unsigned char s[ 64 ];
  int i;

  while ( read_full( s, 64 ) == 64 ) {
    for ( i = 0; i < 64; i++ )
      jfdctint_data[ i ] = s[ i ] - 128;
    jfdctint_jpeg_fdct_islow();
    if ( write( 1, jfdctint_data, sizeof jfdctint_data ) != sizeof jfdctint_data )
      return 1;
  }
  return 0;
}
