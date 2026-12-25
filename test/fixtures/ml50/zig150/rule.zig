pub const Failure = error{ Missing, Overflow, Limit };

pub fn apply(cell: ?*u8, delta: ?u8) Failure!?u8 {
    const ptr = cell orelse return error.Missing;
    const change = delta orelse return null;
    const sum = @addWithOverflow(ptr.*, change);
    if (sum[1] != 0) return error.Overflow;
    if (sum[0] > 200) return error.Limit;
    ptr.* = sum[0];
    return ptr.*;
}
