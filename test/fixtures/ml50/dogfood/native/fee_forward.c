#include <stdint.h>

/* Link the existing fee implementation as a separately replaceable dependency. */
extern int32_t ml50_backend(uint32_t amount, uint32_t *fee_out);

#if defined(_WIN32)
__declspec(dllexport)
#else
__attribute__((visibility("default")))
#endif
int32_t ml50_fee_v1(uint32_t amount, uint32_t *fee_out) {
    return ml50_backend(amount, fee_out);
}
