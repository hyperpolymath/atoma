// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
const std = @import("std");
extern fn advance_five(value: u8) callconv(.c) u8;

test "compiled advance_five matches the widened oracle over all 256 inputs" {
    for (0..256) |i| {
        const value: u8 = @intCast(i);
        const expected: u16 = (@as(u16, value) + 5) % 256;
        try std.testing.expectEqual(expected, @as(u16, advance_five(value)));
    }
}
