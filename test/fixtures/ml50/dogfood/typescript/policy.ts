export function decision(role: number, amount: number): [number, number, number, number, number, number] {
  const allowed = (role === 1 || role === 2) && amount > 0 && amount <= 750;
  const approved = allowed && (amount <= 250 || role === 2);
  const fee = Math.trunc(amount / 10) + (amount < 375 ? 5 : 3);
  return [role, amount, Number(allowed), Number(approved), fee, approved ? amount + fee : 0];
}
