// SPDX-License-Identifier: MPL-2.0
const std = @import("std");
const api = @import("registry");
const builtin = @import("builtin");

fn callback(raw: ?*anyopaque, bytes: ?[*]const u8, len: usize) callconv(.c) c_int {
    const count: *usize = @ptrCast(@alignCast(raw orelse return 4));
    const input = bytes orelse return 4;
    if (len != 2 or input[0] != 11 or input[1] != 22) return 4;
    count.* += 1;
    return 0;
}

fn exercise(registry: *api.Registry, iterations: usize) !usize {
    var calls: usize = 0;
    const input = [_]u8{ 11, 22 };
    for (0..iterations) |_| {
        if (api.uaa_registry_register(registry, 1, callback, &calls) != 0) return error.RegisterFailed;
        const status = api.uaa_registry_call(registry, 1, &input, input.len);
        if (api.uaa_registry_unregister(registry, 1) != 0) return error.UnregisterFailed;
        if (status != 0) return error.CallFailed;
        if (api.uaa_registry_call(registry, 1, &input, input.len) != 11) return error.DetachFailed;
    }
    if (calls != iterations) return error.WrongCallbackCount;
    return calls;
}

pub fn main() !void {
    const registry = api.uaa_registry_create() orelse return error.OutOfMemory;
    errdefer _ = api.uaa_registry_destroy(registry);
    _ = try exercise(registry, 32);
    const iterations = 20_000;
    for (0..3) |sample| {
        var timer = try std.time.Timer.start();
        const calls = try exercise(registry, iterations);
        const elapsed = timer.read();
        if (elapsed == 0) return error.NoTimerResolution;
        var buffer: [256]u8 = undefined;
        const row = try std.fmt.bufPrint(&buffer, "{s}\t{d}\t{d}\t{d}\t{d}\n",
            .{ @tagName(builtin.mode), sample, iterations, calls, elapsed });
        try std.fs.File.stdout().writeAll(row);
    }
    if (api.uaa_registry_destroy(registry) != 0) return error.DestroyFailed;
}
