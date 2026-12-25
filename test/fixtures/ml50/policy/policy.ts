function decision(role: number, amount: number): [number, number, number, number] {
  if ((role !== 1 && role !== 2) || amount < 1 || amount > 1000) {
    return [0, 0, 0, 0];
  }
  const fee = Math.floor(amount / 10) + 5 - (amount >= 500 ? 2 : 0);
  const approved = role === 2 || amount <= 500;
  return [1, fee, Number(approved), approved ? amount + fee : 0];
}

for (let role = -1; role <= 3; role++) {
  for (let amount = -1; amount <= 1001; amount++) {
    console.log(JSON.stringify([role, amount, ...decision(role, amount)]));
  }
}
