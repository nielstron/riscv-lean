/* For randomly generated worlds: print the tree under "." (sorted, so independent of the order
   in which directories are listed), then perform the operations given as arguments and print
   each result.

   For each entry: its path, the type from the directory listing, and
   - regular file: permission bits, link count, size, and up to 64 bytes of contents (or errno);
   - directory: permission bits and link count, then its entries (or errno);
   - symbolic link: its target, and what stat through it gives (type and size, or errno).
   The root itself is not stat'ed, and lstat is not used (exclusions E5 and E6).

   Operations: unlink:P rmdir:P mkdir:P creat:P trunc:P chmod0:P chmod7:P rename:P:Q link:P:Q
   symlink:T:P read:P */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static void show_contents(const char *p) {
  int fd = open(p, O_RDONLY);
  if (fd < 0) { printf(" open:%d", errno); return; }
  char buf[64];
  ssize_t n = read(fd, buf, sizeof buf);
  if (n < 0) printf(" read:%d", errno);
  else { printf(" \""); fwrite(buf, 1, n, stdout); printf("\""); }
  close(fd);
}

static void walk(const char *dir, int depth) {
  DIR *d = opendir(dir);
  if (!d) { printf("%s opendir:%d\n", dir, errno); return; }
  char *names[256]; unsigned char types[256]; int n = 0;
  struct dirent *e;
  while ((e = readdir(d)) && n < 256) {
    if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
    names[n] = strdup(e->d_name); types[n] = e->d_type; n++;
  }
  closedir(d);
  /* sort names, keeping the types with them */
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      if (strcmp(names[j], names[i]) < 0) {
        char *t = names[i]; names[i] = names[j]; names[j] = t;
        unsigned char u = types[i]; types[i] = types[j]; types[j] = u;
      }
  for (int i = 0; i < n; i++) {
    char p[4096];
    snprintf(p, sizeof p, "%s/%s", dir, names[i]);
    struct stat st;
    printf("%s t%d", p, types[i]);
    if (types[i] == DT_LNK) {
      char t[256];
      ssize_t k = readlink(p, t, sizeof t - 1);
      if (k < 0) printf(" readlink:%d", errno); else { t[k] = 0; printf(" -> \"%s\"", t); }
      if (stat(p, &st) < 0) printf(" stat:%d", errno);
      else printf(" target %s size %ld", S_ISDIR(st.st_mode) ? "dir" : S_ISREG(st.st_mode) ? "file" : "other",
                  S_ISREG(st.st_mode) ? (long)st.st_size : 0L);
      printf("\n");
    } else if (stat(p, &st) < 0) {
      printf(" stat:%d\n", errno);
    } else if (S_ISDIR(st.st_mode)) {
      printf(" mode %o nlink %lu\n", st.st_mode & 07777, (unsigned long)st.st_nlink);
      if (depth < 4) walk(p, depth + 1);
    } else {
      printf(" mode %o nlink %lu size %ld", st.st_mode & 07777, (unsigned long)st.st_nlink, (long)st.st_size);
      show_contents(p);
      printf("\n");
    }
    free(names[i]);
  }
}

static int op(char *arg) {
  char *a = strchr(arg, ':');
  if (!a) return -1;
  *a++ = 0;
  char *b = strchr(a, ':');
  if (b) *b++ = 0;
  if (!strcmp(arg, "unlink")) return unlink(a);
  if (!strcmp(arg, "rmdir")) return rmdir(a);
  if (!strcmp(arg, "mkdir")) return mkdir(a, 0750);
  if (!strcmp(arg, "chmod0")) return chmod(a, 0);
  if (!strcmp(arg, "chmod7")) return chmod(a, 0700);
  if (!strcmp(arg, "trunc")) return truncate(a, 3);
  if (!strcmp(arg, "creat")) {
    int fd = open(a, O_CREAT | O_WRONLY | O_TRUNC, 0640);
    if (fd < 0) return -1;
    write(fd, "new\n", 4);
    return close(fd);
  }
  if (!strcmp(arg, "read")) { show_contents(a); return 0; }
  if (!b) return -1;
  if (!strcmp(arg, "rename")) return rename(a, b);
  if (!strcmp(arg, "link")) return link(a, b);
  if (!strcmp(arg, "symlink")) return symlink(a, b);
  return -1;
}

int main(int argc, char **argv) {
  walk(".", 0);
  for (int i = 1; i < argc; i++) {
    printf("op %s:", argv[i]);
    errno = 0;
    int r = op(argv[i]);
    printf(" %d %d\n", r, r < 0 ? errno : 0);
  }
  printf("after\n");
  walk(".", 0);
  return 0;
}
