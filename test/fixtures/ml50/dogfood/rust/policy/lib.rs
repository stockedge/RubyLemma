// W95.2 returns all four outputs, including the fee on a denied request.
pub fn decision(role: u32, amount: u32) -> Option<[u32; 6]> {
    if role > 3 || amount > 751 {
        return None;
    }
    let allowed = matches!(role, 1 | 2) && (1..=750).contains(&amount);
    let approved = allowed && (role == 2 || amount <= 250);
    let fee = amount / 10 + if amount < 375 { 5 } else { 3 };
    let net = if approved { amount + fee } else { 0 };
    Some([role, amount, allowed.into(), approved.into(), fee, net])
}
