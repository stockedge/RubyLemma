#include <stdint.h>
#include <stdio.h>

extern uint32_t range_step(uint8_t *state);

int main(void) {
    for (unsigned a = 0; a < 256; ++a) {
        for (unsigned b = 0; b < 256; ++b) {
            uint8_t bytes[] = {0xA5, a, b, 9, 9, 9, 9, 0x5A};
            uint32_t status = range_step(bytes + 1);
            if (bytes[0] != 0xA5 || bytes[7] != 0x5A || bytes[2] != b || status > 2)
                return 1;
            for (unsigned j = 3; j < 7; ++j)
                if (bytes[j] > 1) return 2;
            if (printf("%u %u %u %u %u %u %u\n", status, bytes[1], bytes[2],
                       bytes[3], bytes[4], bytes[5], bytes[6]) < 0)
                return 3;
        }
    }
    return fflush(stdout) != 0;
}
