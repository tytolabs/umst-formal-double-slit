(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ===================================================================== *)
(*  UMST-Formal-Double-Slit: MeasurementChannel.v                         *)
(*                                                                        *)
(*  Constructive Coq twin of Lean/MeasurementChannel.lean (all 16 thms). *)
(* ===================================================================== *)

From Stdlib Require Import Reals Lra List.
Import ListNotations.

Open Scope R_scope.

Record Mat2 := mkMat2 {
  m00 : R; m01 : R;
  m10 : R; m11 : R;
}.

Definition matT (A : Mat2) : Mat2 := mkMat2 (m00 A) (m10 A) (m01 A) (m11 A).

Definition matMul (A B : Mat2) : Mat2 :=
  mkMat2
    (m00 A * m00 B + m01 A * m10 B) (m00 A * m01 B + m01 A * m11 B)
    (m10 A * m00 B + m11 A * m10 B) (m10 A * m01 B + m11 A * m11 B).

Definition matAdd (A B : Mat2) : Mat2 :=
  mkMat2 (m00 A + m00 B) (m01 A + m01 B) (m10 A + m10 B) (m11 A + m11 B).

Definition matZero : Mat2 := mkMat2 0 0 0 0.
Definition matEye : Mat2 := mkMat2 1 0 0 1.
Definition matTrace (A : Mat2) : R := m00 A + m11 A.
Definition matDiag (d0 d1 : R) : Mat2 := mkMat2 d0 0 0 d1.

Definition matEntry (A : Mat2) (a b : bool) : R :=
  match a, b with
  | false, false => m00 A
  | false, true  => m01 A
  | true,  false => m10 A
  | true,  true  => m11 A
  end.

Definition posSemidef2 (A : Mat2) : Prop :=
  forall x y : R, 0 <= x * (m00 A * x + m01 A * y) + y * (m10 A * x + m11 A * y).

Fixpoint matSum (xs : list Mat2) : Mat2 :=
  match xs with
  | [] => matZero
  | A :: rest => matAdd A (matSum rest)
  end.

Lemma matTrace_add (A B : Mat2) : matTrace (matAdd A B) = matTrace A + matTrace B.
Proof. unfold matTrace, matAdd. simpl. ring. Qed.

Lemma matTrace_mul_cycle (K rho : Mat2) :
  matTrace (matMul (matMul K rho) (matT K)) = matTrace (matMul rho (matMul (matT K) K)).
Proof. unfold matTrace, matMul, matT. simpl. ring. Qed.

Lemma matMul_add_r (A B C : Mat2) : matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C).
Proof. unfold matMul, matAdd. simpl. f_equal; ring. Qed.

Lemma matMul_add_l (A B C : Mat2) : matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C).
Proof. unfold matMul, matAdd. simpl. f_equal; ring. Qed.

Lemma matMul_zero_r (A : Mat2) : matMul A matZero = matZero.
Proof. unfold matMul, matZero. simpl. f_equal; ring. Qed.

Lemma matMul_zero_l (A : Mat2) : matMul matZero A = matZero.
Proof. unfold matMul, matZero. simpl. f_equal; ring. Qed.

Lemma matMul_one_r (A : Mat2) : matMul A matEye = A.
Proof. destruct A. unfold matMul, matEye. simpl. f_equal; ring. Qed.

Lemma matMul_one_l (A : Mat2) : matMul matEye A = A.
Proof. destruct A. unfold matMul, matEye. simpl. f_equal; ring. Qed.

Lemma matAdd_zero_r (A : Mat2) : matAdd A matZero = A.
Proof. destruct A. unfold matAdd, matZero. simpl. f_equal; ring. Qed.

Lemma matAdd_assoc (A B C : Mat2) : matAdd (matAdd A B) C = matAdd A (matAdd B C).
Proof. unfold matAdd. simpl. f_equal; ring. Qed.

Lemma matMul_assoc (A B C : Mat2) : matMul (matMul A B) C = matMul A (matMul B C).
Proof. unfold matMul. simpl. f_equal; ring. Qed.

Lemma matT_mul (A B : Mat2) : matT (matMul A B) = matMul (matT B) (matT A).
Proof. unfold matT, matMul. simpl. f_equal; ring. Qed.

Lemma matSum_app (xs ys : list Mat2) : matSum (xs ++ ys) = matAdd (matSum xs) (matSum ys).
Proof.
  induction xs as [| A rest IH]; simpl.
  - destruct (matSum ys). unfold matAdd, matZero. simpl. f_equal; ring.
  - rewrite IH, matAdd_assoc. reflexivity.
Qed.

Lemma matMul_sum_r (A : Mat2) (xs : list Mat2) :
  matMul A (matSum xs) = matSum (map (matMul A) xs).
Proof.
  induction xs as [| B rest IH]; simpl; [apply matMul_zero_r |].
  rewrite matMul_add_r, IH. reflexivity.
Qed.

Lemma matMul_sum_l (xs : list Mat2) (B : Mat2) :
  matMul (matSum xs) B = matSum (map (fun A => matMul A B) xs).
Proof.
  induction xs as [| A rest IH]; simpl; [apply matMul_zero_l |].
  rewrite matMul_add_l, IH. reflexivity.
Qed.

Record KrausChannel := mkKraus {
  kc_ops : list Mat2;
  kc_tp  : matSum (map (fun K => matMul (matT K) K) kc_ops) = matEye;
}.

Definition krausMap (kappa : KrausChannel) (rho : Mat2) : Mat2 :=
  matSum (map (fun K => matMul (matMul K rho) (matT K)) (kc_ops kappa)).

(* ---- Theorems 1-7: Core CPTP properties ---- *)

Theorem map_expand (kappa : KrausChannel) (rho : Mat2) :
  krausMap kappa rho = matSum (map (fun K => matMul (matMul K rho) (matT K)) (kc_ops kappa)).
Proof. reflexivity. Qed.

Theorem posSemidef_map_term (K rho : Mat2) (hrho : posSemidef2 rho) :
  posSemidef2 (matMul (matMul K rho) (matT K)).
Proof.
  intros x y.
  pose proof (hrho (m00 K * x + m10 K * y) (m01 K * x + m11 K * y)) as H.
  unfold matMul, matT. simpl.
  lra.
Qed.

Lemma posSemidef2_zero : posSemidef2 matZero.
Proof. intros x y. unfold matZero. simpl. lra. Qed.

Lemma posSemidef2_add (A B : Mat2) (hA : posSemidef2 A) (hB : posSemidef2 B) :
  posSemidef2 (matAdd A B).
Proof.
  intros x y. pose proof (hA x y). pose proof (hB x y).
  unfold matAdd. simpl. lra.
Qed.

Theorem map_posSemidef (kappa : KrausChannel) (rho : Mat2) (hrho : posSemidef2 rho) :
  posSemidef2 (krausMap kappa rho).
Proof.
  unfold krausMap. induction (kc_ops kappa) as [| K rest IH]; simpl.
  - exact posSemidef2_zero.
  - apply posSemidef2_add; [apply posSemidef_map_term; exact hrho | exact IH].
Qed.

Theorem trace_mul_sum (rho : Mat2) (fs : list Mat2) :
  fold_right Rplus 0 (map (fun M => matTrace (matMul rho M)) fs) =
    matTrace (matMul rho (matSum fs)).
Proof.
  induction fs as [| M rest IH]; simpl.
  - rewrite matMul_zero_r. unfold matTrace, matZero. simpl. ring.
  - rewrite matMul_add_r, matTrace_add, IH. reflexivity.
Qed.

Theorem trace_map_eq (kappa : KrausChannel) (rho : Mat2) :
  matTrace (krausMap kappa rho) =
    matTrace (matMul rho (matSum (map (fun K => matMul (matT K) K) (kc_ops kappa)))).
Proof.
  unfold krausMap. induction (kc_ops kappa) as [| K rest IH]; simpl.
  - rewrite matMul_zero_r. unfold matTrace, matZero. simpl. ring.
  - rewrite matTrace_add, matMul_add_r, matTrace_add, IH, matTrace_mul_cycle. reflexivity.
Qed.

Theorem trace_map_one (kappa : KrausChannel) (rho : Mat2) (htr : matTrace rho = 1) :
  matTrace (krausMap kappa rho) = 1.
Proof.
  rewrite trace_map_eq, (kc_tp kappa), matMul_one_r. exact htr.
Qed.

(* ---- Theorem 8: Identity channel ---- *)

Definition identityChannel : KrausChannel.
Proof.
  refine (mkKraus [matEye] _).
  simpl. unfold matAdd, matMul, matT, matEye, matZero. simpl. f_equal; ring.
Defined.

Theorem identity_map (rho : Mat2) : krausMap identityChannel rho = rho.
Proof.
  unfold krausMap, identityChannel. simpl.
  rewrite matAdd_zero_r, matMul_one_l.
  destruct rho. unfold matMul, matT, matEye. simpl. f_equal; ring.
Qed.

(* ---- Theorems 9-10: Composition ---- *)

Definition composeOps (ks1 ks2 : list Mat2) : list Mat2 :=
  flat_map (fun K2 => map (fun K1 => matMul K2 K1) ks1) ks2.

Lemma compose_tp_aux_gen (ks1 l2 : list Mat2) :
  matSum (map (fun K => matMul (matT K) K) (composeOps ks1 l2)) =
    matSum (map (fun K1 => matMul (matMul (matT K1) (matSum (map (fun K2 => matMul (matT K2) K2) l2))) K1) ks1).
Proof.
  unfold composeOps.
  induction l2 as [| K2 rest IH]; simpl.
  - induction ks1 as [| K1 r1 IH1]; simpl; [reflexivity |].
    rewrite matMul_zero_r, matMul_zero_l, <- IH1, matAdd_zero_r. reflexivity.
  - rewrite map_app, matSum_app, IH.
    clear IH. induction ks1 as [| K1 r1 IH1]; simpl.
    + unfold matAdd, matZero. simpl. f_equal; ring.
    + rewrite <- IH1.
      assert (Hterm :
        matMul (matT (matMul K2 K1)) (matMul K2 K1) =
          matMul (matMul (matT K1) (matMul (matT K2) K2)) K1).
      { rewrite matT_mul, !matMul_assoc. reflexivity. }
      rewrite Hterm, matMul_add_r, matMul_add_l.
      unfold matAdd. simpl. f_equal; ring.
Qed.

Lemma compose_tp_aux (ks1 ks2 : list Mat2)
    (htp1 : matSum (map (fun K => matMul (matT K) K) ks1) = matEye)
    (htp2 : matSum (map (fun K => matMul (matT K) K) ks2) = matEye) :
  matSum (map (fun K => matMul (matT K) K) (composeOps ks1 ks2)) = matEye.
Proof.
  rewrite compose_tp_aux_gen, htp2.
  replace (map (fun K1 => matMul (matMul (matT K1) matEye) K1) ks1)
     with (map (fun K1 => matMul (matT K1) K1) ks1).
  - exact htp1.
  - apply map_ext. intro K1. rewrite matMul_one_r. reflexivity.
Qed.

Definition composeChannel (k1 k2 : KrausChannel) : KrausChannel :=
  mkKraus (composeOps (kc_ops k1) (kc_ops k2)) (compose_tp_aux (kc_ops k1) (kc_ops k2) (kc_tp k1) (kc_tp k2)).

Theorem compose_map (k1 k2 : KrausChannel) (rho : Mat2) :
  krausMap (composeChannel k1 k2) rho = krausMap k2 (krausMap k1 rho).
Proof.
  unfold krausMap, composeChannel, composeOps. simpl.
  induction (kc_ops k2) as [| K2 rest IH]; simpl; [reflexivity |].
  rewrite map_app, matSum_app, IH. f_equal.
  rewrite matMul_sum_r, matMul_sum_l, !map_map. f_equal.
  apply map_ext. intro K1.
  rewrite matT_mul, !matMul_assoc. reflexivity.
Qed.

Theorem apply_compose (k1 k2 : KrausChannel) (rho : Mat2) :
  krausMap (composeChannel k1 k2) rho = krausMap k2 (krausMap k1 rho).
Proof. exact (compose_map k1 k2 rho). Qed.

(* ---- Theorems 11-16: Which-path qubit channel ---- *)

Definition pathProjector (i : bool) : Mat2 :=
  if i then mkMat2 0 0 0 1 else mkMat2 1 0 0 0.

Theorem pathProjector_conjTranspose (i : bool) : matT (pathProjector i) = pathProjector i.
Proof. destruct i; reflexivity. Qed.

Theorem pathProjector_mul_self (i : bool) :
  matMul (pathProjector i) (pathProjector i) = pathProjector i.
Proof. destruct i; unfold pathProjector, matMul; simpl; f_equal; ring. Qed.

Theorem pathProjector_mul_orthogonal (i j : bool) (hij : i <> j) :
  matMul (pathProjector i) (pathProjector j) = matZero.
Proof.
  destruct i, j; try (exfalso; apply hij; reflexivity);
  unfold pathProjector, matMul, matZero; simpl; f_equal; ring.
Qed.

Theorem pathProjector_tp_aux :
  matSum (map (fun K => matMul (matT K) K) [pathProjector false; pathProjector true]) = matEye.
Proof.
  simpl. unfold pathProjector, matAdd, matMul, matT, matZero, matEye. simpl. f_equal; ring.
Qed.

Definition whichPathChannel : KrausChannel :=
  mkKraus [pathProjector false; pathProjector true] pathProjector_tp_aux.

Theorem pathProjector_conj_mul_entry (i a b : bool) (rho : Mat2) :
  matEntry (matMul (matMul (pathProjector i) rho) (pathProjector i)) a b =
    if andb (Bool.eqb a i) (Bool.eqb b i) then matEntry rho i i else 0.
Proof.
  destruct i, a, b; unfold pathProjector, matMul, matEntry; simpl; ring.
Qed.

Theorem whichPath_map_eq_diagonal (rho : Mat2) :
  krausMap whichPathChannel rho = matDiag (m00 rho) (m11 rho).
Proof.
  unfold krausMap, whichPathChannel. simpl.
  unfold pathProjector, matAdd, matMul, matT, matZero, matDiag. simpl. f_equal; ring.
Qed.

Theorem whichPath_map_apply_entry (rho : Mat2) (a b : bool) :
  matEntry (krausMap whichPathChannel rho) a b =
    if Bool.eqb a b then matEntry rho a a else 0.
Proof.
  rewrite whichPath_map_eq_diagonal.
  destruct a, b; unfold matDiag, matEntry; simpl; reflexivity.
Qed.
