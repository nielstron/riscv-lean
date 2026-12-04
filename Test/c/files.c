/* stdio on files, directories, stat, rename and unlink, with error messages on stderr */
#include <dirent.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static int cmp(const void *a, const void *b) {
  return strcmp(*(char *const *)a, *(char *const *)b);
}

int main(void) {
  if (mkdir("out", 0755) != 0) { perror("mkdir out"); return 1; }
  for (int i = 0; i < 3; i++) {
    char name[32];
    snprintf(name, sizeof name, "out/file%d.txt", i);
    FILE *f = fopen(name, "w");
    if (!f) { perror(name); return 1; }
    for (int j = 0; j <= i; j++) fprintf(f, "line %d of %s\n", j, name);
    fclose(f);
  }
  FILE *f = fopen("out/file2.txt", "r");
  char line[128];
  while (fgets(line, sizeof line, f)) fputs(line, stdout);
  fclose(f);

  struct stat st;
  if (stat("out/file1.txt", &st) == 0)
    printf("size %lld mode %o links %ld\n", (long long)st.st_size, st.st_mode & 07777, (long)st.st_nlink);
  if (stat("missing", &st) != 0) perror("stat missing");
  if (rename("out/file0.txt", "renamed.txt") != 0) perror("rename");
  if (unlink("out/file1.txt") != 0) perror("unlink");
  if (rmdir("out") != 0) perror("rmdir out");
  if (link("renamed.txt", "out/link.txt") != 0) perror("link");
  if (symlink("../renamed.txt", "out/sym") != 0) perror("symlink");

  DIR *d = opendir("out");
  if (!d) { perror("opendir"); return 1; }
  char *names[16];
  int n = 0;
  struct dirent *e;
  while ((e = readdir(d)) && n < 16) names[n++] = strdup(e->d_name);
  closedir(d);
  qsort(names, n, sizeof names[0], cmp);
  for (int i = 0; i < n; i++) printf("entry %s\n", names[i]);

  FILE *g = fopen("out/sym", "a");
  fprintf(g, "appended through a symlink\n");
  fclose(g);
  if (fopen("out/file1.txt", "r") == NULL) fprintf(stderr, "fopen: errno %d (%s)\n", errno, strerror(errno));
  return 0;
}
