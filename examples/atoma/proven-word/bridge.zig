// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
const decoder = @import("bits8_decode_word.zig");

// This test-only C ABI retains all 256 byte values and a separate refusal code.
export fn atoma_proven_decode_word(raw: u64) callconv(.c) u16 {
    const byte = decoder.decodeWord(raw) catch return 256;
    return byte;
}
