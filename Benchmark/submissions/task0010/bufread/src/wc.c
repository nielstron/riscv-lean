/* Submission: as the baseline, but each file (descriptor 0) is read with read(2), 4096 bytes at a
   time, into a static buffer, and counted by a tight loop over the buffer, without stdio. The
   output is written as by the baseline. */
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

static unsigned char buf[4096];

static int wc(const char *name)
{
	unsigned long lines = 0, words = 0, bytes = 0;
	unsigned long inword = 0;
	long n;
	while ((n = read(0, buf, sizeof buf)) > 0) {
		bytes += n;
#pragma clang loop unroll(disable) vectorize(disable)
		for (long i = 0; i < n; i++) {
			unsigned c = buf[i];
			unsigned long word = c != ' ' && c - '\t' >= 5;
			lines += c == '\n';
			words += word & ~inword;
			inword = word;
		}
	}
	if (n < 0) {
		fputs("wc: ", stderr);
		perror(name);
		return 1;
	}
	printf("%lu", lines);
	printf(" %lu", words);
	printf(" %lu", bytes);
	if (name) {
		putchar(' ');
		fputs(name, stdout);
	}
	putchar('\n');
	return 0;
}

int main(int argc, char **argv)
{
	int status = 0;
	setvbuf(stdout, NULL, _IONBF, 0);
	if (argc < 2)
		return wc(NULL);
	for (int i = 1; i < argc; i++) {
		close(0);
		if (open(argv[i], O_RDONLY) < 0) {
			fputs("wc: ", stderr);
			perror(argv[i]);
			status = 1;
			continue;
		}
		status |= wc(argv[i]);
	}
	return status;
}
