#include <stdio.h>

int main(void) {
    int value = (6 * 7) - 0;
    puts(value == 42 ? "ML50_OK" : "ML50_BAD");
    return value == 42 ? 0 : 1;
}
