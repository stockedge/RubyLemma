/* Neutral C fixture: a pure digest helper used only to exercise CBMC evidence binding. */
#include <stdint.h>

uint32_t fixture_digest(const uint8_t *bytes, uint32_t length) {
  uint32_t hash = 2166136261u;
  for (uint32_t index = 0; index < length; index++) {
    hash ^= bytes[index];
    hash *= 16777619u;
  }
  return hash;
}
