let calls: number = 0;
function touch(): boolean { calls++; return true; }
const zero: number = 1 / 0;
const missing: number | null = null;
console.log(JSON.stringify({
  neg_lhs: -3 / 2, neg_rhs: 3 / -2,
  zero: String(zero),
  max_plus_one: Number.MAX_SAFE_INTEGER + 1,
  null: missing, short_circuit: [false && touch(), calls], unicode: "猫" + "🙂"
}));
