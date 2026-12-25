const std = @import("std");

pub fn main() !void {
    const text = @embedFile("rule.zig");
    const alloc = std.heap.page_allocator;
    var tree = try std.zig.Ast.parse(alloc, text, .zig);
    defer tree.deinit(alloc);
    if (tree.errors.len != 0 or tree.rootDecls().len != 2) return error.Syntax;
    const tokens = tree.tokens;
    const out = std.io.getStdOut().writer();
    for (tokens.items(.tag), 0..) |tag, i| {
        if (tag == .angle_bracket_right) {
            const j: u32 = @intCast(i + 1);
            if (j >= tokens.len or tokens.items(.tag)[j] != .number_literal) return error.Threshold;
            const start = tokens.items(.start)[j];
            const literal = tree.tokenSlice(j);
            try out.print("{d} {d} {s}\n", .{ start, start + literal.len, literal });
        }
    }
}
