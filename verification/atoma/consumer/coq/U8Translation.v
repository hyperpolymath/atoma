(* SPDX-License-Identifier: MPL-2.0 *)
(* SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
From Coq Require Import Arith.
Require AtomaProof SourceBytes U8Source.

Lemma evaluated_agreement :
  U8Source.check SourceBytes.bytes AtomaProof.body AtomaProof.specification =
  Some (true, true).
Proof. vm_compute. reflexivity. Qed.

Theorem byte_translation_agrees : forall x, x < 256 ->
  U8Source.run SourceBytes.bytes x =
  Some (AtomaProof.body x, AtomaProof.specification x).
Proof.
  exact (@U8Source.check_agrees SourceBytes.bytes AtomaProof.body
            AtomaProof.specification evaluated_agreement).
Qed.

Theorem interpreted_contract_holds : forall x, x < 256 ->
  exists result, U8Source.run SourceBytes.bytes x = Some (result, result).
Proof.
  intros x Hx.
  rewrite (byte_translation_agrees x Hx).
  exists (AtomaProof.specification x).
  now rewrite (AtomaProof.atoma_u8 x Hx).
Qed.

Print Assumptions byte_translation_agrees.
Print Assumptions interpreted_contract_holds.
