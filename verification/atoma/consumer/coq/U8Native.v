(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
From Coq Require Import List Arith.
Require AtomaProof NativeTrace SourceBytes U8Source U8Translation.

Definition byte_domain := seq 0 256.

Theorem native_symbol_matches_source :
  option_map fst (U8Source.parse_named SourceBytes.bytes) = Some NativeTrace.symbol.
Proof. vm_compute. reflexivity. Qed.

Theorem native_trace_matches_model :
  NativeTrace.bytes = map AtomaProof.body byte_domain.
Proof. vm_compute. reflexivity. Qed.

Theorem native_byte_agrees : forall input, input < 256 ->
  nth_error NativeTrace.bytes input = Some (AtomaProof.body input) /\
  nth_error NativeTrace.bytes input = Some (AtomaProof.specification input) /\
  U8Source.run SourceBytes.bytes input =
    Some (AtomaProof.body input, AtomaProof.specification input).
Proof.
  intros input H.
  assert (Hbody : nth_error NativeTrace.bytes input = Some (AtomaProof.body input)).
  { rewrite native_trace_matches_model.
    apply map_nth_error.
    unfold byte_domain.
    rewrite (@nth_error_nth' nat (seq 0 256) input 0) by now rewrite seq_length.
    now rewrite seq_nth by exact H. }
  split; [exact Hbody | split].
  - now rewrite <- (AtomaProof.atoma_u8 input H).
  - exact (U8Translation.byte_translation_agrees input H).
Qed.

Print Assumptions native_symbol_matches_source.
Print Assumptions native_trace_matches_model.
Print Assumptions native_byte_agrees.
