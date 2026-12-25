#include <stdint.h>
#include <stdio.h>

/* Independent instruction probe. Preserve RFLAGS before any comparison. */
int main(void) {
    for (unsigned a = 0; a < 256; ++a) {
        for (unsigned b = 0; b < 256; ++b) {
            uint8_t operands[] = {a, b};
            unsigned long flags;
            unsigned result;
            __asm__ volatile (
                "movzbl (%%rdi), %%eax\n\t"
                "addb 1(%%rdi), %%al\n\t"
                "pushfq\n\t"
                "popq %1"
                : "=&a"(result), "=r"(flags)
                : "D"(operands)
                : "cc", "memory");
            if (printf("%u %lu %lu %lu %lu %lu %lu\n", result, flags & 1,
                       (flags >> 2) & 1, (flags >> 4) & 1, (flags >> 6) & 1,
                       (flags >> 7) & 1, (flags >> 11) & 1) < 0)
                return 1;
        }
    }
    return fflush(stdout) != 0;
}
