#[no_mangle]
pub extern "C" fn score(x: u32, y: u32) -> u32 {
    x.wrapping_mul(13).wrapping_add(y) ^ 37
}
