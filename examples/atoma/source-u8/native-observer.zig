// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
const std = @import("std");

comptime {
    _ = std.start;
}

const Export = struct {
    extern fn @"ATOMA_EXPORT"(input: u8) callconv(.c) u8;
};

pub fn main() !void {
    var trace: [256]u8 = undefined;
    for (&trace, 0..) |*result, input| {
        result.* = Export.@"ATOMA_EXPORT"(@intCast(input));
    }
    try std.fs.File.stdout().writeAll(&trace);
}
