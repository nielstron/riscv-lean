/* sbase cksum.c with the CRC loop rewritten to slicing-by-8 and a larger read buffer.
   See LICENSE file for copyright and license details. */
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>

#include "util.h"

static int ret = 0;
#include "crc8tab.h"

static void
cksum(int fd, const char *s)
{
	ssize_t n;
	size_t len = 0, i;
	uint32_t ck = 0;
	unsigned char buf[16 * BUFSIZ];

	while ((n = read(fd, buf, sizeof(buf))) > 0) {
		const unsigned char *p = buf;
		size_t m = n;
		/* eight bytes at a time: the CRC register is xored into the first four */
		for (; m >= 8; m -= 8, p += 8) {
			uint32_t x = ck ^ ((uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 |
			                   (uint32_t)p[2] << 8 | p[3]);
			ck = crc8tab[7][x >> 24] ^ crc8tab[6][(x >> 16) & 0xff] ^
			     crc8tab[5][(x >> 8) & 0xff] ^ crc8tab[4][x & 0xff] ^
			     crc8tab[3][p[4]] ^ crc8tab[2][p[5]] ^
			     crc8tab[1][p[6]] ^ crc8tab[0][p[7]];
		}
		for (; m; m--, p++)
			ck = (ck << 8) ^ crc8tab[0][(ck >> 24) ^ *p];
		len += n;
	}
	if (n < 0) {
		weprintf("read %s:", s ? s : "<stdin>");
		ret = 1;
		return;
	}

	for (i = len; i; i >>= 8)
		ck = (ck << 8) ^ crc8tab[0][(ck >> 24) ^ (i & 0xFF)];

	printf("%"PRIu32" %zu", ~ck, len);
	if (s) {
		putchar(' ');
		fputs(s, stdout);
	}
	putchar('\n');
}

static void
usage(void)
{
	eprintf("usage: %s [file ...]\n", argv0);
}

int
main(int argc, char *argv[])
{
	int fd;

	ARGBEGIN {
	default:
		usage();
	} ARGEND

	if (!argc) {
		cksum(0, NULL);
	} else {
		for (; *argv; argc--, argv++) {
			if (!strcmp(*argv, "-")) {
				*argv = "<stdin>";
				fd = 0;
			} else if ((fd = open(*argv, O_RDONLY)) < 0) {
				weprintf("open %s:", *argv);
				ret = 1;
				continue;
			}
			cksum(fd, *argv);
			if (fd != 0)
				close(fd);
		}
	}

	ret |= fshut(stdout, "<stdout>");

	return ret;
}
