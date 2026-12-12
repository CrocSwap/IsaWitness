/* SPDX-License-Identifier: Apache-2.0 */
#define _GNU_SOURCE
#include <asm/ptrace.h>
#include <elf.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <unistd.h>

static int read_el0_mode(int cpu)
{
    struct user_pt_regs regs;
    struct iovec view = { .iov_base = &regs, .iov_len = sizeof(regs) };
    cpu_set_t cpus;
    int status;
    pid_t child = fork();

    if (child < 0)
        return -1;
    if (child == 0) {
        CPU_ZERO(&cpus);
        CPU_SET(cpu, &cpus);
        if (sched_setaffinity(0, sizeof(cpus), &cpus) ||
            ptrace(PTRACE_TRACEME, 0, NULL, NULL) < 0)
            _exit(1);
        raise(SIGSTOP);
        _exit(0);
    }

    if (waitpid(child, &status, 0) != child)
        goto cleanup;
    if (!WIFSTOPPED(status))
        return -1;
    if (ptrace(PTRACE_GETREGSET, child, (void *)NT_PRSTATUS, &view) < 0 ||
        view.iov_len != sizeof(regs) ||
        ptrace(PTRACE_CONT, child, NULL, NULL) < 0)
        goto cleanup;
    if (waitpid(child, &status, 0) != child)
        goto cleanup;
    if (WIFSTOPPED(status))
        goto cleanup;
    if (!WIFEXITED(status) || WEXITSTATUS(status) != 0)
        return -1;
    printf("%d\t0x%02llx\n", cpu, (unsigned long long)(regs.pstate & 0x1f));
    return (regs.pstate & 0x1f) != 0;
cleanup:
    kill(child, SIGKILL);
    waitpid(child, NULL, 0);
    return -1;
}

int main(void)
{
    cpu_set_t available;
    int errors = 0;

    if (sched_getaffinity(0, sizeof(available), &available)) {
        perror("sched_getaffinity");
        return 1;
    }

    puts("cpu\tPSTATE.M[4:0]");
    for (int cpu = 0; cpu < CPU_SETSIZE; ++cpu) {
        if (!CPU_ISSET(cpu, &available))
            continue;
        int result = read_el0_mode(cpu);
        if (result < 0)
            fprintf(stderr, "EL0 mode readback failed for CPU %d\n", cpu);
        errors += result != 0;
    }
    return errors != 0;
}
