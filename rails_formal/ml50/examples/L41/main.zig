const std = @import("std");
pub fn main() !void {
    const days: u32 = 500;
    try std.fs.File.stdout().writeAll(if (days <= 500) "1\n" else "0\n");
}
