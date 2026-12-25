use std::hint::black_box;
use std::panic::catch_unwind;

fn main() {
    let mut calls = 0;
    let mut touch = || { calls += 1; true };
    let result = black_box(false) && touch();
    let zero = catch_unwind(|| 1_i64 / black_box(0)).expect_err("expected division panic");
    let overflow = catch_unwind(|| black_box(i64::MAX) + 1).expect_err("expected overflow panic");
    assert!(zero.downcast_ref::<&str>().unwrap().contains("divide by zero"));
    assert!(overflow.downcast_ref::<&str>().unwrap().contains("overflow"));
    let missing: Option<i64> = None;
    println!(r#"{{"neg_lhs":{},"neg_rhs":{},"zero":"div_by_zero","max_plus_one":"overflow_panic","null":{},"short_circuit":[{},{}],"unicode":"{}"}}"#,
        -3_i64 / 2, 3_i64 / -2, missing.map_or("null".to_string(), |x| x.to_string()),
        result, calls, String::from("猫") + "🙂");
}
