use std::io::{self, BufRead};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let Some((a, b)) = line.split_once(' ') else { panic!("invalid row") };
        let Some(order) = decode(a,b) else {
            println!("range");
            continue;
        };
        let view = &order;
        let (units, price) = (view.units, view.price);
        let amount = fee(order);
        let raw = match panic::catch_unwind(|| probe(units.unwrap_or(0), price)) {
            Ok(v) => v.to_string(),
            Err(e) => {
                let msg = e.downcast_ref::<&str>().copied()
                    .or_else(|| e.downcast_ref::<String>().map(String::as_str)).unwrap();
                assert!(msg.contains("overflow"));
                "panic".to_owned()
            }
        };
        println!("{amount:?} {raw}");
    }
}
