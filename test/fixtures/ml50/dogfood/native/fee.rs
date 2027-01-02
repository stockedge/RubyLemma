/// # Safety
/// A non-null output must be aligned and writable for one u32.
#[no_mangle]
pub unsafe extern "C" fn ml50_fee_v1(amount: u32, output: *mut u32) -> i32 {
    if output.is_null() {
        return 2;
    }
    if amount > 750 {
        return 1;
    }
    let surcharge = if amount < 375 { 5 } else { 3 };
    unsafe { output.write(amount / 10 + surcharge) };
    0
}

// W191.1: check the exported function against the consumer's declared ABI.
const _: unsafe extern "C" fn(u32, *mut u32) -> i32 = ml50_fee_v1;
