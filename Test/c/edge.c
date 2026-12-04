/* Edge cases of path resolution and open flags: each call's result and errno is printed.
   (Calls the model excludes are in excl_*.c.) */
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static void show(const char *what, long r) {
  printf("%-34s %ld %s\n", what, r, r < 0 ? strerror(errno) : "");
  errno = 0;
}

int main(void) {
  show("mkdir d", mkdir("d", 0755));
  show("mkdir e", mkdir("e", 0755));
  show("mkdir e/sub", mkdir("e/sub", 0755));
  int fd = open("f", O_CREAT | O_WRONLY, 0644);
  show("open f creat", fd);
  show("write f", write(fd, "0123456789", 10));
  show("close f", close(fd));

  show("open f/ (file with slash)", open("f/", O_RDONLY));
  show("open new/ O_CREAT", open("new/", O_CREAT | O_WRONLY, 0644));
  show("mkdir d2/ (trailing slash)", mkdir("d2/", 0755));
  show("unlink d/", unlink("d/"));
  show("rmdir f", rmdir("f"));
  show("rename f d (file over dir)", rename("f", "d"));
  show("rename d f (dir over file)", rename("d", "f"));
  show("rename d e (dir over non-empty)", rename("d", "e"));
  show("rename d d2 (dir over empty)", rename("d", "d2"));
  show("rename f f (same)", rename("f", "f"));
  show("link f e/sub/g", link("f", "e/sub/g"));
  show("link f e/sub/g again", link("f", "e/sub/g"));
  show("link missing h", link("missing", "h"));
  show("symlink a -> b", symlink("b", "a"));
  show("symlink b -> a", symlink("a", "b"));
  show("open a (loop)", open("a", O_RDONLY));
  show("symlink fl -> f", symlink("f", "fl"));
  show("open fl O_NOFOLLOW", open("fl", O_RDONLY | O_NOFOLLOW));
  show("open fl/ (symlink to file, slash)", open("fl/", O_RDONLY));
  char buf[4];
  show("readlink fl into 2 bytes", readlink("fl", buf, 2));
  show("truncate f -1", truncate("f", -1));
  show("truncate e", truncate("e", 0));

  fd = open("f", O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0644);
  show("open f append cloexec", fd);
  show("F_GETFL (wronly|append)", fcntl(fd, F_GETFL));
  show("F_GETFD (cloexec)", fcntl(fd, F_GETFD));
  show("F_SETFL nonblock", fcntl(fd, F_SETFL, O_NONBLOCK));
  show("F_GETFL after setfl", fcntl(fd, F_GETFL));
  show("write after clearing append", write(fd, "ab", 2));
  show("F_SETFD 0", fcntl(fd, F_SETFD, 0));
  show("F_GETFD after setfd", fcntl(fd, F_GETFD));
  show("close", close(fd));
  fd = open(".", O_RDONLY | O_DIRECTORY);
  show("F_GETFL (directory)", fcntl(fd, F_GETFL));
  show("read directory fd", read(fd, buf, 4));
  show("write directory fd", write(fd, buf, 1));
  show("lseek directory fd", lseek(fd, 0, SEEK_CUR));
  show("close", close(fd));
  show("close again", close(fd));
  show("F_GETFL closed fd", fcntl(fd, F_GETFL));
  fd = open("f", O_RDONLY);
  show("read f", read(fd, buf, 4));
  show("lseek f end", lseek(fd, 0, SEEK_END));
  show("lseek f whence 9", lseek(fd, 0, 9));
  show("close", close(fd));
  return 0;
}
