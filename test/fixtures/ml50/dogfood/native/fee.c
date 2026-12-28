#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#define ML50_EXPORT __declspec(dllexport)
#else
#define ML50_EXPORT __attribute__((visibility("default")))
#endif

/* ABI v1: 0=success, 1=amount outside 0..750, 2=NULL output pointer. */
ML50_EXPORT int32_t ml50_fee_v1(uint32_t amount, uint32_t *fee_out) {
    if (fee_out == NULL) {
        return 2;
    }
    if (amount > 750U) {
        return 1;
    }

    *fee_out = amount / 10U + (amount < 375U ? 5U : 3U);
    return 0;
}
