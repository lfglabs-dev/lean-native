// peak PROGRAM [ARGS...]: the exit status and the peak resident memory in KiB of a program, whose output is thrown away.
//
// The kernel starts a child's peak with the memory of the process that made it, so what is written here is at least the
// size of this small program, and that of a script would hide the peak of a program that is smaller than Python.
#include <fcntl.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  pid_t child = fork();
  if (child == 0) {
    int null = open("/dev/null", O_WRONLY);
    if (null < 0 || dup2(null, 1) < 0 || dup2(null, 2) < 0) _exit(126);
    execv(argv[1], argv + 1);
    _exit(127);
  }
  int status;
  struct rusage use;
  if (child < 0 || wait4(child, &status, 0, &use) != child) return 1;
  printf("%d %ld\n", status, use.ru_maxrss);
}
