// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
const std = @import("std");

comptime {
    _ = std.start;
}

extern fn atoma_proven_decode_word(raw: u64) callconv(.c) u16;

// Each record carries the actual argument and result, both little-endian.
fn record(out: *[10]u8, raw: u64) void {
    std.mem.writeInt(u64, out[0..8], raw, .little);
    std.mem.writeInt(u16, out[8..10], atoma_proven_decode_word(raw), .little);
}

pub fn main() !void {
    const stdout = std.fs.File.stdout();
    for (0..256) |byte| {
        const canonical = (@as(u64, byte) << 32) | 1;
        var rows: [58][10]u8 = undefined;
        record(&rows[0], canonical);
        var index: usize = 1;
        for (0..64) |bit| {
            if (32 <= bit and bit < 40) continue;
            record(&rows[index], canonical ^ (@as(u64, 1) << @as(u6, @intCast(bit))));
            index += 1;
        }
        record(&rows[index], canonical ^ ((@as(u64, 1) << 1) | (@as(u64, 1) << 40)));
        try stdout.writeAll(std.mem.asBytes(&rows));
    }
    var maximum: [10]u8 = undefined;
    record(&maximum, std.math.maxInt(u64));
    try stdout.writeAll(&maximum);
}
