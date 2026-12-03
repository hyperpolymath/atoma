(* SPDX-License-Identifier: MPL-2.0 *)
(* Copyright (c) 2026 Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk> *)
From Coq Require Import Bool List NArith.
Require Import CanonicalWord WordSource.
Import ListNotations.
Open Scope N_scope.

Definition row := (N * N)%type.

Definition wire_result (result : option N) : N :=
  match result with Some byte => byte | None => 256 end.

Definition expected_row (raw : N) : row :=
  (raw, wire_result (CanonicalWord.decode raw)).

Definition flip_mask (bit : nat) : N := N.shiftl 1 (N.of_nat bit).

Definition cases (byte : nat) : list N :=
  let raw := CanonicalWord.encode (N.of_nat byte) in
  let single_bit := map (fun bit => N.lxor raw (flip_mask bit))
    (seq 0 32 ++ seq 40 24) in
  raw :: single_bit ++ [N.lxor raw (N.lor (flip_mask 1) (flip_mask 40))].

Definition corpus : list (list N) :=
  map cases (seq 0 256) ++ [[18446744073709551615]].

Definition check_row (raw : N) (actual : row) : bool :=
  let '(input, result) := actual in
  (input =? raw) && (result =? wire_result (CanonicalWord.decode raw)).

Fixpoint check_group (inputs : list N) (actual : list row) : bool :=
  match inputs, actual with
  | [], [] => true
  | raw :: inputs', current :: actual' =>
      check_row raw current && check_group inputs' actual'
  | _, _ => false
  end.

Fixpoint check_groups (inputs : list (list N)) (actual : list (list row)) : bool :=
  match inputs, actual with
  | [], [] => true
  | group :: inputs', observed :: actual' =>
      check_group group observed && check_groups inputs' actual'
  | _, _ => false
  end.

Definition check (actual : list (list row)) : bool := check_groups corpus actual.

Lemma check_group_sound : forall inputs actual,
  check_group inputs actual = true -> actual = map expected_row inputs.
Proof.
  induction inputs as [|raw inputs IH]; intros [|[input result] actual] H;
    try discriminate.
  - reflexivity.
  - cbn [check_group check_row] in H.
    apply andb_true_iff in H as [Hrow Hrest].
    apply andb_true_iff in Hrow as [Hinput Hresult].
    apply N.eqb_eq in Hinput. apply N.eqb_eq in Hresult.
    subst input result. cbn. now rewrite (IH actual Hrest).
Qed.

Lemma check_groups_sound : forall inputs actual,
  check_groups inputs actual = true -> actual = map (map expected_row) inputs.
Proof.
  induction inputs as [|group inputs IH]; intros [|current actual] H;
    try discriminate.
  - reflexivity.
  - cbn [check_groups] in H. apply andb_true_iff in H as [Hgroup Hrest].
    cbn. now rewrite (check_group_sound group current Hgroup), (IH actual Hrest).
Qed.

Theorem check_sound : forall actual,
  check actual = true -> actual = map (map expected_row) corpus.
Proof. apply check_groups_sound. Qed.

Theorem check_source : forall source encoder actual raw result,
  WordSource.check source encoder = true ->
  check actual = true ->
  In (raw, result) (concat actual) ->
  WordSource.run source encoder raw = Some (CanonicalWord.decode raw) /\
  result = wire_result (CanonicalWord.decode raw).
Proof.
  intros source encoder actual raw result Hsource Hchecked Hin.
  rewrite (check_sound actual Hchecked) in Hin.
  apply in_concat in Hin as [group [Hgroup Hin]].
  apply in_map_iff in Hgroup as [inputs [<- _]].
  apply in_map_iff in Hin as [input [E _]].
  unfold expected_row in E. inversion E; subst.
  split; [now apply WordSource.source_corresponds | reflexivity].
Qed.
