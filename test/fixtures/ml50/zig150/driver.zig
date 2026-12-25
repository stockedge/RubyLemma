const std = @import("std");
const rule = @import("rule.zig");

pub fn main() !void {
    const out = std.io.getStdOut().writer();
    for (0..257) |i| {
        for (0..257) |j| {
            var slot: u8 = if (i == 0) 0 else @intCast(i - 1);
            const p: ?*u8 = if (i == 0) null else &slot;
            const delta: ?u8 = if (j == 0) null else @intCast(j - 1);
            const code: u16 = if (rule.apply(p, delta)) |v|
                (if (v) |n| @as(u16, n) else @as(u16, 256))
            else |err| switch (err) {
                error.Missing => 257,
                error.Overflow => 258,
                error.Limit => 259,
            };
            const after: u16 = if (p) |ptr| ptr.* else 256;
            try out.print("{d} {d}\n", .{ code, after });
        }
    }
}
