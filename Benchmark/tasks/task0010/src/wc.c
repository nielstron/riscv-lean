/* Baseline: wc. For each file named on the command line (or standard input, when there is none)
   prints the number of newlines, words (maximal runs of bytes other than the six white-space
   characters of the C locale) and bytes, as "lines words bytes name" (without the name for
   standard input). A file that cannot be opened or read is reported on standard error; the exit
   status is then 1, otherwise 0.

   Each file is opened as descriptor 0, the lowest free one once 0 is closed, so that the one
   counting routine reads standard input in every case, with getc. Standard output is unbuffered,
   so that each count line is written as soon as it is known. */
#include <ctype.h>
#include <fcntl.h>
#include <stdio.h>
#include <unistd.h>

/* counts standard input to its end and prints the counts, followed by name if it is not null */
static int wc(const char *name)
{
	unsigned long lines = 0, words = 0, bytes = 0;
	int c, inword = 0;
	while ((c = getc(stdin)) != EOF) {
		bytes++;
		if (c == '\n')
			lines++;
		if (isspace(c))
			inword = 0;
		else if (!inword) {
			inword = 1;
			words++;
		}
	}
	if (ferror(stdin)) {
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
		clearerr(stdin);
		status |= wc(argv[i]);
	}
	return status;
}
