type Role =
  | { kind: "guest" }
  | { kind: "member"; credits: number }
  | { kind: "admin"; quota: bigint; active: boolean };

export function permit(role: Role | null | undefined, cost: number): string {
  if (!Number.isSafeInteger(cost) || cost < 0) return "invalid";
  if (role === undefined) return "missing";
  if (role === null) return "anonymous";
  if (typeof role !== "object" || Array.isArray(role)) return "invalid";
  switch (role.kind) {
    case "guest": return "deny";
    case "member":
      if (!Number.isSafeInteger(role.credits) || role.credits < 0) return "invalid";
      return role.credits - cost >= 10 ? "allow" : "deny";
    case "admin":
      if (typeof role.quota !== "bigint" || typeof role.active !== "boolean") return "invalid";
      return role.active && role.quota >= BigInt(cost) + 9007199254740993n ? "allow" : "deny";
    default: return "invalid";
  }
}
