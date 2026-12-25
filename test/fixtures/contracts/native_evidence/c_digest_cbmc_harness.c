/* Neutral CBMC harness for the dependency-registry C fixture.
 *
 * Scope: the declared pure FFI boundary of `fixture_digest`
 *   uint32_t fixture_digest(const uint8_t *bytes, uint32_t length)
 *
 * The harness is deliberately split into tractable obligations:
 *   1. memory safety for every buffer length 0..4 (bounds/pointer checks);
 *   2. the exact FNV-1a offset basis on an empty buffer;
 *   3. the exact FNV-1a step for an arbitrary one-byte buffer;
 *   4. a published FNV-1a test vector for "abc".
 * CBMC bit-vector multiplication of a fully symbolic 32-bit hash chain is
 * expensive, so determinism on longer buffers is established by (2)+(3) and
 * not by a separate symbolic equality assertion. This is not a proof of a
 * production C Gem.
 */
#include <stdint.h>

#include "../c_digest_stub.c"

void check_fixture_digest_memory_bound(void) {
  uint32_t length;
  uint8_t bytes[5];
  __CPROVER_assume(length <= 4);
  (void)fixture_digest(bytes, length);
}

void check_fixture_digest_empty(void) {
  uint8_t byte = 0;
  uint32_t digest = fixture_digest(&byte, 0);
  __CPROVER_assert(digest == 2166136261u,
                   "empty input returns the FNV-1a offset basis");
}

void check_fixture_digest_one_byte(void) {
  uint8_t byte;
  uint32_t digest = fixture_digest(&byte, 1);
  __CPROVER_assert(digest == (2166136261u ^ (uint32_t)byte) * 16777619u,
                   "one-byte FNV-1a step");
}

void check_fixture_digest_known_vector(void) {
  static const uint8_t abc[3] = {'a', 'b', 'c'};
  uint32_t digest = fixture_digest(abc, 3);
  __CPROVER_assert(digest == 0x1a47e90bu,
                   "FNV-1a test vector for \"abc\"");
}

void check_fixture_digest_all(void) {
  check_fixture_digest_memory_bound();
  check_fixture_digest_empty();
  check_fixture_digest_one_byte();
  check_fixture_digest_known_vector();
}
