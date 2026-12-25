let calls = 0;
function touch() { calls++; return true; }
const zero = 1 / 0;
console.log(JSON.stringify({
  neg_lhs: -3 / 2, neg_rhs: 3 / -2,
  zero: String(zero),
  max_plus_one: Number.MAX_SAFE_INTEGER + 1,
  null: null, short_circuit: [false && touch(), calls], unicode: "猫" + "🙂"
}));
