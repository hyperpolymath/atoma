// SPDX-License-Identifier: MPL-2.0
// SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Experimental source-bound u8 model with one export, one input, one return,
//! and an equality postcondition. Parsing and lowering remain trusted.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Ast = std.zig.Ast;

const max_nodes = 63;
const max_depth = 16;
const max_tokens = 256;
const NodeIndex = u8;

const Span = struct {
    start: usize,
    end: usize,
};

const Expr = union(enum) {
    input,
    literal: u8,
    group: NodeIndex,
    add_wrap: struct { left: NodeIndex, right: NodeIndex },
};

const Node = struct {
    expr: Expr,
    span: Span,
    // Each wrapping add requires a u8 operand. An input-free expression can
    // only be an integer literal (possibly grouped), still needing coercion.
    has_input: bool,
};

const Body = struct {
    nodes: [max_nodes]Node = undefined,
    len: u8 = 0,

    fn root(self: *const Body) NodeIndex {
        return self.len - 1;
    }

    fn append(self: *Body, node: Node) NodeIndex {
        const index = self.len;
        self.nodes[index] = node;
        self.len += 1;
        return index;
    }

    pub fn eval(self: *const Body, x: u8) u8 {
        return self.evalNode(self.root(), x);
    }

    fn evalNode(self: *const Body, index: NodeIndex, x: u8) u8 {
        return switch (self.nodes[index].expr) {
            .input => x,
            .literal => |n| n,
            .group => |child| self.evalNode(child, x),
            .add_wrap => |op| self.evalNode(op.left, x) +% self.evalNode(op.right, x),
        };
    }

    fn smt(self: *const Body, index: NodeIndex, w: *std.Io.Writer) std.Io.Writer.Error!void {
        switch (self.nodes[index].expr) {
            .input => try w.writeAll("x"),
            .literal => |n| try w.print("(_ bv{d} 8)", .{n}),
            .group => |child| try self.smt(child, w),
            .add_wrap => |op| {
                try w.writeAll("(bvadd ");
                try self.smt(op.left, w);
                try w.writeByte(' ');
                try self.smt(op.right, w);
                try w.writeByte(')');
            },
        }
    }

    fn coq(self: *const Body, index: NodeIndex, w: *std.Io.Writer, operand: bool) std.Io.Writer.Error!void {
        switch (self.nodes[index].expr) {
            .input => try w.writeAll("x"),
            .literal => |n| try w.print("{d}", .{n}),
            .group => |child| {
                try w.writeByte('(');
                try self.coq(child, w, false);
                try w.writeByte(')');
            },
            .add_wrap => |op| {
                if (operand) try w.writeByte('(');
                try w.writeByte('(');
                try self.coq(op.left, w, true);
                try w.writeAll(" + ");
                try self.coq(op.right, w, true);
                try w.writeAll(") mod 256");
                if (operand) try w.writeByte(')');
            },
        }
    }
};

const Contract = struct {
    add: u8,
    span: Span,

    pub fn expected(self: Contract, x: u8) u8 {
        return x +% self.add;
    }
};

pub const Program = struct {
    body: Body,
    contract: Contract,
    source_hash: [32]u8,

    pub fn counterexample(self: *const Program) ?u8 {
        for (0..256) |i| {
            const x: u8 = @intCast(i);
            if (self.body.eval(x) != self.contract.expected(x)) return x;
        }
        return null;
    }

    pub fn emit(self: *const Program, w: *std.Io.Writer) !void {
        const hash = std.fmt.bytesToHex(self.source_hash, .lower);
        try w.print("; atoma.source.u8.v1 source-blake3:{s}\n", .{hash});
        try w.writeAll("; Warrant only: frontend and compiler refinement remain trusted\n(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (not (= ");
        try self.body.smt(self.body.root(), w);
        try w.print(" (bvadd x (_ bv{d} 8)))))\n(check-sat)\n", .{self.contract.add});
    }

    /// A closed finite-model theorem, not a Zig/compiler refinement proof or
    /// a translation of a solver certificate. A wrong body emits a false
    /// obligation that Coq must reject; no evaluator verdict selects the proof.
    pub fn emitCoq(self: *const Program, w: *std.Io.Writer) !void {
        const hash = std.fmt.bytesToHex(self.source_hash, .lower);
        try w.print("(* atoma.source.u8.coq.v1 source-blake3:{s} *)\n", .{hash});
        try w.writeAll("From Coq Require Import Arith List Bool.\nDefinition body (x : nat) : nat := ");
        try self.body.coq(self.body.root(), w, false);
        try w.print(".\nDefinition specification (x : nat) : nat := (x + {d}) mod 256.\n", .{self.contract.add});
        try w.writeAll(
            \\Definition domain_check : bool :=
            \\  forallb (fun x => Nat.eqb (body x) (specification x)) (seq 0 256).
            \\Lemma domain_checked : domain_check = true.
            \\Proof. vm_compute. reflexivity. Qed.
            \\Theorem atoma_u8 : forall x : nat, x < 256 -> body x = specification x.
            \\Proof.
            \\  intros x Hx. apply Nat.eqb_eq.
            \\  assert (Hin : In x (seq 0 256)).
            \\  { apply in_seq. split; [apply Nat.le_0_l | exact Hx]. }
            \\  pose proof domain_checked as H.
            \\  unfold domain_check in H. rewrite forallb_forall in H.
            \\  exact (H x Hin).
            \\Qed.
            \\Print Assumptions atoma_u8.
            \\
        );
    }

    /// Restate the expected theorem from source. Referring to body/specification
    /// inside the returned library would only check that library against itself.
    pub fn emitCoqAudit(self: *const Program, w: *std.Io.Writer) !void {
        const hash = std.fmt.bytesToHex(self.source_hash, .lower);
        try w.print("(* atoma.source.u8.audit.v1 source-blake3:{s} *)\n", .{hash});
        try w.writeAll("From Coq Require Import Arith.\nRequire Import AtomaProof.\nCheck (AtomaProof.atoma_u8 : forall x : nat, x < 256 -> ");
        try self.body.coq(self.body.root(), w, false);
        try w.print(" = (x + {d}) mod 256).\nPrint Assumptions AtomaProof.atoma_u8.\n", .{self.contract.add});
    }
};

pub const Diagnostic = struct {
    offset: usize = 0,
    reason: []const u8 = "source could not be read by the frontend",

    fn record(self: *Diagnostic, offset: usize, reason: []const u8) void {
        self.* = .{ .offset = offset, .reason = reason };
    }

    pub fn location(self: Diagnostic, src: []const u8) struct { line: usize, column: usize } {
        var line: usize = 1;
        var column: usize = 1;
        for (src[0..self.offset]) |byte| {
            if (byte == '\n') {
                line += 1;
                column = 1;
            } else column += 1;
        }
        return .{ .line = line, .column = column };
    }
};

fn tokenSpan(ast: *const Ast, token: Ast.TokenIndex) Span {
    const start: usize = ast.tokenStart(token);
    return .{ .start = start, .end = start + ast.tokenSlice(token).len };
}

const Cursor = struct {
    ast: *const Ast,
    diag: *Diagnostic,
    pos: Ast.TokenIndex = 0,

    fn text(self: *Cursor) []const u8 {
        return self.ast.tokenSlice(self.pos);
    }

    fn refuse(self: *Cursor, token: Ast.TokenIndex, reason: []const u8) error{UnsupportedSource} {
        self.diag.record(self.ast.tokenStart(token), reason);
        return error.UnsupportedSource;
    }

    fn take(self: *Cursor, want: []const u8) !void {
        if (!std.mem.eql(u8, self.text(), want)) return self.refuse(self.pos, "expected the closed export or single-return syntax");
        self.pos += 1;
    }

    fn ident(self: *Cursor) ![]const u8 {
        if (self.ast.tokenTag(self.pos) != .identifier) return self.refuse(self.pos, "expected a plain identifier");
        const name = self.text();
        if (name.len == 0 or name[0] == '@' or std.mem.eql(u8, name, "_") or std.zig.isPrimitive(name))
            return self.refuse(self.pos, "quoted, discard, and primitive names are outside the profile");
        self.pos += 1;
        return name;
    }

    fn lowerExpr(self: *Cursor, body: *Body, input: []const u8, node: Ast.Node.Index, depth: usize) error{UnsupportedSource}!NodeIndex {
        const ast = self.ast;
        const token = ast.nodeMainToken(node);
        if (depth > max_depth) return self.refuse(token, "expression depth exceeds 16");
        var lowered: Node = .{ .expr = undefined, .span = tokenSpan(ast, token), .has_input = false };
        switch (ast.nodeTag(node)) {
            .identifier => {
                if (!std.mem.eql(u8, ast.tokenSlice(token), input)) return self.refuse(token, "expected the declared u8 parameter");
                lowered.expr = .input;
                lowered.has_input = true;
            },
            .number_literal => {
                const n = switch (std.zig.parseNumberLiteral(ast.tokenSlice(token))) {
                    .int => |value| std.math.cast(u8, value) orelse return self.refuse(token, "expected an integer literal in 0..255"),
                    else => return self.refuse(token, "expected an integer literal in 0..255"),
                };
                lowered.expr = .{ .literal = n };
            },
            .grouped_expression => {
                const child_node, const close_token = ast.nodeData(node).node_and_token;
                const child = try self.lowerExpr(body, input, child_node, depth + 1);
                lowered.expr = .{ .group = child };
                lowered.span.end = tokenSpan(ast, close_token).end;
                lowered.has_input = body.nodes[child].has_input;
            },
            .add_wrap => {
                const left_node, const right_node = ast.nodeData(node).node_and_node;
                const left = try self.lowerExpr(body, input, left_node, depth + 1);
                const right = try self.lowerExpr(body, input, right_node, depth + 1);
                if (!body.nodes[left].has_input and !body.nodes[right].has_input)
                    return self.refuse(token, "wrapping addition requires an operand typed by the u8 parameter");
                lowered.expr = .{ .add_wrap = .{ .left = left, .right = right } };
                lowered.span = .{ .start = body.nodes[left].span.start, .end = body.nodes[right].span.end };
                lowered.has_input = true;
            },
            else => return self.refuse(token, "unsupported return expression; expected parameter, u8 literal, grouping, or +%"),
        }
        if (body.len == max_nodes) return self.refuse(token, "expression exceeds 63 nodes");
        return body.append(lowered);
    }
};

pub fn lower(alloc: Allocator, src: []const u8, diagnostic: ?*Diagnostic) !Program {
    var local_diag: Diagnostic = .{};
    const diag = diagnostic orelse &local_diag;
    diag.* = .{};
    if (std.mem.indexOfScalar(u8, src, 0)) |offset| {
        diag.record(offset, "embedded NUL byte");
        return error.ParseError;
    }
    const srcz = try alloc.dupeZ(u8, src);
    defer alloc.free(srcz);
    // Bound work in the pinned Zig parser before it sees nested syntax.
    var tokenizer = std.zig.Tokenizer.init(srcz);
    for (0..max_tokens + 1) |count| {
        const token = tokenizer.next();
        if (token.tag == .eof) break;
        if (count == max_tokens) {
            diag.record(token.loc.start, "source exceeds 256 tokens");
            return error.UnsupportedSource;
        }
    }
    var ast = try Ast.parse(alloc, srcz, .zig);
    defer ast.deinit(alloc);
    if (ast.errors.len != 0) {
        diag.record(ast.tokenStart(ast.errors[0].token), "invalid Zig syntax");
        return error.ParseError;
    }
    var c = Cursor{ .ast = &ast, .diag = diag };
    var post_token: ?Ast.TokenIndex = null;
    while (ast.tokenTag(c.pos) == .doc_comment) : (c.pos += 1) {
        const comment = std.mem.trim(u8, c.text()[3..], " \t\r");
        if (std.mem.startsWith(u8, comment, "@ensures ")) {
            if (post_token != null) {
                diag.record(ast.tokenStart(c.pos), "duplicate @ensures clause");
                return error.UnsupportedContract;
            }
            post_token = c.pos;
        } else if (std.mem.indexOfScalar(u8, comment, '@') != null) {
            diag.record(ast.tokenStart(c.pos), "unsupported contract annotation");
            return error.UnsupportedContract;
        }
    }
    const annotation = post_token orelse {
        diag.record(ast.tokenStart(c.pos), "expected an @ensures clause on the export");
        return error.MissingContract;
    };

    // Constrain the declaration independently from lowering the return value.
    try c.take("export");
    const fn_token = c.pos;
    try c.take("fn");
    const function_name = try c.ident();
    try c.take("(");
    const input_token = c.pos;
    const input = try c.ident();
    if (std.mem.eql(u8, input, function_name)) return c.refuse(input_token, "parameter shadows the export name");
    try c.take(":");
    try c.take("u8");
    try c.take(")");
    try c.take("callconv");
    try c.take("(");
    try c.take(".");
    try c.take("c");
    try c.take(")");
    try c.take("u8");
    const block_token = c.pos;
    try c.take("{");
    const return_token = c.pos;
    try c.take("return");

    const decls = ast.rootDecls();
    if (decls.len == 0 or ast.nodeTag(decls[0]) != .fn_decl or ast.nodeMainToken(decls[0]) != fn_token)
        return c.refuse(fn_token, "expected a top-level function definition");
    if (decls.len != 1) return c.refuse(ast.firstToken(decls[1]), "expected exactly one top-level declaration");
    const block = ast.nodeData(decls[0]).node_and_node[1];
    var statement_buffer: [2]Ast.Node.Index = undefined;
    const statements = ast.blockStatements(&statement_buffer, block) orelse return c.refuse(block_token, "expected a plain function block");
    if (ast.nodeMainToken(block) != block_token or statements.len == 0 or ast.nodeTag(statements[0]) != .@"return" or ast.nodeMainToken(statements[0]) != return_token)
        return c.refuse(return_token, "expected one return statement");
    if (statements.len != 1) return c.refuse(ast.nodeMainToken(statements[1]), "expected one return statement");
    const expr = ast.nodeData(statements[0]).opt_node.unwrap() orelse return c.refuse(return_token, "expected a return value");
    if (ast.firstToken(expr) != c.pos) return c.refuse(c.pos, "expected the return expression");
    var body: Body = .{};
    _ = try c.lowerExpr(&body, input, expr, 1);
    c.pos = ast.lastToken(expr) + 1;
    try c.take(";");
    try c.take("}");
    if (ast.tokenTag(c.pos) != .eof) return c.refuse(c.pos, "expected the end of the closed module");

    const contract_span = tokenSpan(&ast, annotation);
    const formula = std.mem.trim(u8, ast.tokenSlice(annotation)[3..], " \t\r")[9..];
    const add = parseContract(formula, input) catch |err| {
        diag.record(contract_span.start, "expected @ensures result == <parameter> +% <u8>");
        return err;
    };
    var hash: [32]u8 = undefined;
    var hasher = std.crypto.hash.Blake3.init(.{});
    hasher.update("atoma.source.u8.v1\n");
    hasher.update(src);
    hasher.final(&hash);
    return .{ .body = body, .contract = .{ .add = add, .span = contract_span }, .source_hash = hash };
}

fn parseContract(formula: []const u8, input: []const u8) !u8 {
    var words = std.mem.tokenizeAny(u8, formula, " \t\r");
    for ([_][]const u8{ "result", "==", input, "+%" }) |want| {
        if (!std.mem.eql(u8, words.next() orelse return error.UnsupportedContract, want)) return error.UnsupportedContract;
    }
    const add = std.fmt.parseInt(u8, words.next() orelse return error.UnsupportedContract, 0) catch return error.UnsupportedContract;
    if (words.next() != null) return error.UnsupportedContract;
    return add;
}

const good =
    \\/// @ensures result == x +% 1
    \\export fn increment(x: u8) callconv(.c) u8 { return x +% 1; }
;

test "source-derived u8 obligation includes overflow edge and source identity" {
    const p = try lower(std.testing.allocator, good, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());
    try std.testing.expectEqual(@as(u8, 0), p.body.eval(255));
    const q = try lower(std.testing.allocator, good ++ "\n// changed source\n", null);
    try std.testing.expect(!std.mem.eql(u8, &p.source_hash, &q.source_hash));
    var out = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer out.deinit();
    try p.emit(&out.writer);
    try std.testing.expect(std.mem.indexOf(u8, out.written(), "(bvadd x (_ bv1 8))") != null);
}

test "wrong body with unchanged contract has a counterexample" {
    const bad =
        \\/// @ensures result == x +% 1
        \\export fn increment(x: u8) callconv(.c) u8 { return x +% 2; }
    ;
    const p = try lower(std.testing.allocator, bad, null);
    try std.testing.expectEqual(@as(?u8, 0), p.counterexample());
}

test "closed pilot rejects calls imports branching ordinary addition and contracts it cannot interpret" {
    const prefix = "/// @ensures result == x +% 1\nexport fn increment(x: u8) callconv(.c) u8 { ";
    for ([_][]const u8{
        prefix ++ "return increment(x); }",
        prefix ++ "return x + 1; }",
        prefix ++ "if (x == 0) return 1; return x; }",
        prefix ++ "return x +% 256; }",
        good ++ "\nconst other = @import(\"other.zig\");",
    }) |src| try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, src, null));
    try std.testing.expectError(error.MissingContract, lower(std.testing.allocator, "const hidden = @import(\"other.zig\");\n" ++ good, null));
    try std.testing.expectError(error.UnsupportedContract, lower(std.testing.allocator, "/// @requires true\n" ++ good, null));
    try std.testing.expectError(error.UnsupportedContract, lower(std.testing.allocator, "/// @ensures result == x +% 1\n" ++ good, null));
    try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, "/// @ensures result == _ +% 1\nexport fn f(_: u8) callconv(.c) u8 { return _; }", null));
    try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, "/// @ensures result == x +% 1\nexport fn bool(x: u8) callconv(.c) u8 { return x; }", null));
}

test "grouped operands retain their source span and take their type from either side" {
    const src = "/// @ensures result == value +% 0\nexport fn identity(value: u8) callconv(.c) u8 { return (1) +% (value +% 0xff); }";
    const p = try lower(std.testing.allocator, src, null);
    try std.testing.expectEqual(@as(?u8, null), p.counterexample());
    const span = p.body.nodes[p.body.root()].span;
    try std.testing.expectEqualStrings("(1) +% (value +% 0xff)", src[span.start..span.end]);
    try std.testing.expectEqualStrings("/// @ensures result == value +% 0", src[p.contract.span.start..p.contract.span.end]);
}

test "nested unsupported operations report the offending token" {
    const prefix = "/// @ensures result == x +% 1\nexport fn increment(x: u8) callconv(.c) u8 { return ";
    for ([_][]const u8{ "x +% (2 + 3)", "x +% (2 +% 3)", "x +% 0x_1" }, [_][]const u8{ "+", "+%", "0x_1" }) |expr, token| {
        var diagnostic: Diagnostic = .{};
        const src = try std.fmt.allocPrint(std.testing.allocator, "{s}{s}; }}", .{ prefix, expr });
        defer std.testing.allocator.free(src);
        try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, src, &diagnostic));
        try std.testing.expectEqualStrings(token, src[diagnostic.offset..][0..token.len]);
        try std.testing.expectEqual(@as(usize, 2), diagnostic.location(src).line);
    }
    const deep = prefix ++ ("(" ** 16) ++ "x" ++ (")" ** 16) ++ "; }";
    try std.testing.expectError(error.UnsupportedSource, lower(std.testing.allocator, deep, null));
}
