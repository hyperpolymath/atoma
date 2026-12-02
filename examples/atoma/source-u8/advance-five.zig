// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
/// @ensures result == value +% 5
export fn advance_five(value: u8) callconv(.c) u8 {
    return (value +% 253) +% 8;
}
