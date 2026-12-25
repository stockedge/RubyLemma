/* Neutral CBMC negative harness: deliberately asserts a false FNV-1a value.
 * The captured run must be rejected by the dependency registry and must never
 * be promoted to a proved contract. */
#include <stdint.h>

#include "../c_digest_stub.c"

void check_deliberately_failing_vector(void) {
  static const uint8_t abc[3] = {'a', 'b', 'c'};
  uint32_t digest = fixture_digest(abc, 3);
  __CPROVER_assert(digest == 0xdeadbeefu, "deliberately wrong FNV-1a value");
}
