fn main() {
    let value = (6 * 7) - 0;
    println!("{}", if value == 42 { "ML50_OK" } else { "ML50_BAD" });
    if value != 42 {
        std::process::exit(1);
    }
}
