// Built as C17 and C++20. Neither undefined operation is executed.
#include <stdint.h>
#include <stdio.h>
#include <limits.h>
#include <stdbool.h>

static int calls;
static bool touch(void) { ++calls; return true; }

int main(void) {
    if (INT_MAX != INT32_MAX) return 1;
    volatile int divisor = 0, maximum = INT_MAX;
    int sum;
    bool overflow = __builtin_add_overflow(maximum, 1, &sum);
    const void *missing = NULL;
    bool result = false && touch();
    if (divisor != 0 || !overflow) return 2;
    printf("{\"neg_lhs\":%d,\"neg_rhs\":%d,\"zero\":\"undefined_division\","
           "\"max_plus_one\":\"undefined_overflow\",\"null\":%s,"
           "\"short_circuit\":[%s,%d],\"unicode\":\"%s\"}\n",
           -3 / 2, 3 / -2, missing == NULL ? "null" : "false",
           result ? "true" : "false", calls, "猫" "🙂");
    return 0;
}
