/**
 * @param {boolean} active
 * @param {number | bigint | null | undefined} id
 * @param {number | bigint} expected
 * @param {bigint | "" | " " | "0" | "01" | "2" | "-5" | "1.5" | null | undefined} cost
 * @param {bigint} quota
 * @returns {string}
 */
export function authorize(active, id, expected, cost, quota) {
  if (id === undefined) return "missing";
  if (id === null) return "revoked";
  return active && id === expected && !!cost && BigInt(cost) >= 0n && quota - BigInt(cost) >= 0n ? "allow" : "deny";
}
