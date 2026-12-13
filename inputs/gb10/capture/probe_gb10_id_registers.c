// Check Linux's EL0 emulation of S3_0_C0_C{0,2..7}_*, on each allowed PE.
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <asm/hwcap.h>

static sigjmp_buf recover;

static void on_sigill(int signal)
{
    (void)signal;
    siglongjmp(recover, 1);
}

#define READ(CRM, OP2) do { \
    enum { key = 0xc000 + 8 * (CRM) + (OP2) }; \
    if (sigsetjmp(recover, 1) == 0) { \
        uint64_t value; \
        __asm__ volatile("mrs %0, S3_0_C0_C" #CRM "_" #OP2 : "=r"(value)); \
        printf("%d %04x %016" PRIx64 "\n", sched_getcpu(), key, value); \
    } else { \
        printf("%d %04x SIGILL\n", sched_getcpu(), key); \
    } \
} while (0)

#define READ_CRM(CRM) do { \
    READ(CRM, 0); READ(CRM, 1); READ(CRM, 2); READ(CRM, 3); \
    READ(CRM, 4); READ(CRM, 5); READ(CRM, 6); READ(CRM, 7); \
} while (0)

int main(void)
{
    cpu_set_t allowed, one;
    struct sigaction action = { .sa_handler = on_sigill };

    if (!(getauxval(AT_HWCAP) & HWCAP_CPUID)) {
        fputs("Linux EL0 ID-register emulation is unavailable\n", stderr);
        return EXIT_FAILURE;
    }
    if (sigemptyset(&action.sa_mask) || sigaction(SIGILL, &action, NULL) ||
        sched_getaffinity(0, sizeof(allowed), &allowed)) {
        perror("setup");
        return EXIT_FAILURE;
    }
    for (int cpu = 0; cpu < CPU_SETSIZE; cpu++) {
        if (!CPU_ISSET(cpu, &allowed))
            continue;
        CPU_ZERO(&one);
        CPU_SET(cpu, &one);
        if (sched_setaffinity(0, sizeof(one), &one) || sched_getcpu() != cpu) {
            perror("set CPU affinity");
            return EXIT_FAILURE;
        }
        READ_CRM(0);
        READ_CRM(2);
        READ_CRM(3);
        READ_CRM(4);
        READ_CRM(5);
        READ_CRM(6);
        READ_CRM(7);
    }
    return EXIT_SUCCESS;
}
