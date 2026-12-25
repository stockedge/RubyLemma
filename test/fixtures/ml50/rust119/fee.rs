pub struct Order {
    pub units: Option<u16>,
    pub price: u16,
}

fn subtotal(order: &Order) -> Result<u16, u8> {
    let n = order.units.ok_or(1u8)?;
    if n == 0 { return Err(2); }
    n.checked_mul(order.price).ok_or(3)
}

pub fn fee(order: Order) -> Result<u16, u8> {
    let base = subtotal(&order)?;
    base.checked_add(7).ok_or(4)
}

pub fn probe(x: u16, y: u16) -> u16 {
    x * y + 7
}
