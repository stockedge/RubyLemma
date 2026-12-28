// Independent executable interpretation of RF36 requirements 1 through 5.
// Input is a fixed-width TSV record with bare labels and JSON scalar numbers.
// Only the synthetic domain is supported. No generated code or answers enter here.
use std::io::{self, Read};

fn decide(line: &str) -> Result<&'static str, &'static str> {
    let fields = line.split('\t').collect::<Vec<_>>();
    let [role, owner, tenant, actor, requester, total, used, requested] = fields[..] else {
        return Err("expected eight input fields");
    };
    for label in [role, owner, tenant] {
        if label.is_empty()
            || !label
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
        {
            return Err("invalid label");
        }
    }
    let integer = |s: &str| {
        s.parse::<i64>()
            .map_err(|_| "expected signed 64-bit integer")
    };
    let actor_id = integer(actor)?;
    let requester_id = integer(requester)?;
    let budget = i128::from(integer(total)?);
    let consumed = i128::from(integer(used)?);
    if let Some(text) = requested
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
    {
        if !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) {
            return Ok("invalid");
        }
        return Err("unsupported request encoding");
    }
    let days = i128::from(integer(requested)?);
    if days < 1 || consumed < 0 || consumed > budget {
        return Ok("invalid");
    }
    let spent = consumed + days;
    if spent > budget || actor_id == requester_id || owner != tenant || role != "manager" {
        return Ok("deny");
    }
    Ok("allow")
}

fn main() -> Result<(), &'static str> {
    let mut input = String::new();
    io::stdin()
        .read_to_string(&mut input)
        .map_err(|_| "read failed")?;
    let results = input.lines().map(decide).collect::<Result<Vec<_>, _>>()?;
    if results.is_empty() {
        return Err("empty input");
    }
    println!("{}", results.join("\n"));
    Ok(())
}
