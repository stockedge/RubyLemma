const std = @import("std");

pub fn main() !void {
    const text = try std.process.getEnvVarOwned(std.heap.page_allocator, "BYTE");
    defer std.heap.page_allocator.free(text);
    const n = try std.fmt.parseInt(u8, text, 10);
    std.debug.print("{d}\n", .{n + 1});
}
