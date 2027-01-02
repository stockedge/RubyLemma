use std::io::{self, BufRead};

fn parse(line: &str) -> Option<[u32; 6]> {
    let (role, amount) = line.split_once(' ')?;
    let role = role.parse().ok()?;
    let amount = amount.parse().ok()?;
    if line != format!("{role} {amount}") {
        return None;
    }
    policy::decision(role, amount)
}

fn main() {
    let rows: Option<Vec<_>> = io::stdin()
        .lock()
        .lines()
        .map(|line| parse(&line.ok()?))
        .collect();
    let Some(rows) = rows.filter(|v| !v.is_empty()) else {
        eprintln!("expected role 0..3 and amount 0..751");
        std::process::exit(2);
    };
    for row in rows {
        println!("{row:?}");
    }
}
