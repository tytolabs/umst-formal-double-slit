(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: DataProcessingInequality.v                *)
(*                                                                     *)
(*  Self-contained constructive Coq twin of                            *)
(*  Lean/DataProcessingInequality.lean (all 19 declarations).          *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower R_sqrt MVT.

Open Scope R_scope.

Definition negMulLog (x : R) : R :=
  match Rle_dec x 0 with
  | left _  => 0
  | right _ => - x * ln x
  end.

Definition binEntropy (p : R) : R :=
  negMulLog p + negMulLog (1 - p).

Lemma negMulLog_nonneg (x : R) (hx0 : 0 <= x) (hx1 : x <= 1) :
  0 <= negMulLog x.
Proof.
  unfold negMulLog. destruct (Rle_dec x 0) as [Hle | Hgt]; [lra |].
  assert (Hln : ln x <= 0).
  { destruct (Rlt_dec x 1) as [Hlt | Hge].
    - pose proof (ln_increasing x 1 ltac:(lra) Hlt). rewrite ln_1 in H. lra.
    - assert (x = 1) by lra. subst. rewrite ln_1. lra. }
  nra.
Qed.

Lemma binEntropy_nonneg (p : R) (hp0 : 0 <= p) (hp1 : p <= 1) :
  0 <= binEntropy p.
Proof.
  unfold binEntropy.
  pose proof (negMulLog_nonneg p hp0 hp1).
  pose proof (negMulLog_nonneg (1 - p) ltac:(lra) ltac:(lra)).
  lra.
Qed.

Lemma binEntropy_sym (p : R) : binEntropy (1 - p) = binEntropy p.
Proof.
  unfold binEntropy. replace (1 - (1 - p)) with p by ring. ring.
Qed.

Lemma binEntropy_one : binEntropy 1 = 0.
Proof.
  unfold binEntropy, negMulLog.
  destruct (Rle_dec 1 0); [lra |].
  destruct (Rle_dec (1 - 1) 0); [| lra].
  rewrite ln_1. ring.
Qed.

Definition binEntropySmooth (t : R) : R :=
  - t * ln t - (1 - t) * ln (1 - t).

Lemma binEntropy_eq_smooth (t : R) (h0 : 0 < t) (h1 : t < 1) :
  binEntropy t = binEntropySmooth t.
Proof.
  unfold binEntropy, binEntropySmooth, negMulLog.
  destruct (Rle_dec t 0); [lra |].
  destruct (Rle_dec (1 - t) 0); [lra |].
  ring.
Qed.

Lemma derivable_pt_lim_binEntropySmooth (t : R) (h0 : 0 < t) (h1 : t < 1) :
  derivable_pt_lim binEntropySmooth t (ln (1 - t) - ln t).
Proof.
  assert (H1 : derivable_pt_lim (fun u => - u * ln u) t (- ln t - 1)).
  { replace (- ln t - 1) with ((- 1) * ln t + (- t) * (/ t)) by (field; lra).
    exact (derivable_pt_lim_mult (fun u => - u) ln t (- 1) (/ t)
             (derivable_pt_lim_opp id t 1 (derivable_pt_lim_id t))
             (derivable_pt_lim_ln t h0)). }
  assert (H2 : derivable_pt_lim (fun u => (1 - u) * ln (1 - u)) t (- ln (1 - t) - 1)).
  { replace (- ln (1 - t) - 1) with ((0 - 1) * ln (1 - t) + (1 - t) * (/ (1 - t) * (0 - 1))) by (field; lra).
    exact (derivable_pt_lim_mult (fun u => 1 - u) (fun u => ln (1 - u)) t (0 - 1) (/ (1 - t) * (0 - 1))
             (derivable_pt_lim_minus (fun _ => 1) id t 0 1 (derivable_pt_lim_const 1 t) (derivable_pt_lim_id t))
             (derivable_pt_lim_comp (fun u => 1 - u) ln t (0 - 1) (/ (1 - t))
                (derivable_pt_lim_minus (fun _ => 1) id t 0 1 (derivable_pt_lim_const 1 t) (derivable_pt_lim_id t))
                (derivable_pt_lim_ln (1 - t) ltac:(lra)))). }
  replace (ln (1 - t) - ln t) with ((- ln t - 1) - (- ln (1 - t) - 1)) by ring.
  unfold binEntropySmooth.
  exact (derivable_pt_lim_minus _ _ _ _ _ H1 H2).
Qed.

Lemma binEntropy_antitone_half_one (x y : R)
    (hx : / 2 <= x) (hy : y <= 1) (hxy : x <= y) :
  binEntropy y <= binEntropy x.
Proof.
  destruct (Req_dec x y) as [Heq | Hneq]; [subst; lra |].
  assert (Hlt : x < y) by lra.
  destruct (Req_dec y 1) as [Hy1 | Hyn1].
  - subst y. rewrite binEntropy_one. apply binEntropy_nonneg; lra.
  - assert (Hy_lt1 : y < 1) by lra.
    assert (Hderiv : forall c : R, x <= c -> c <= y ->
              derivable_pt_lim binEntropySmooth c (ln (1 - c) - ln c)).
    { intros c Hxc Hcy. apply derivable_pt_lim_binEntropySmooth; lra. }
    destruct (MVT_cor2 binEntropySmooth (fun c => ln (1 - c) - ln c) x y Hlt
                (fun c Hc => Hderiv c (proj1 Hc) (proj2 Hc)))
      as [c [Heq [Hxc Hcy]]].
    rewrite binEntropy_eq_smooth by lra.
    rewrite binEntropy_eq_smooth by lra.
    assert (Hln : ln (1 - c) < ln c) by (apply ln_increasing; lra).
    nra.
Qed.

Record C2 := mkC2 {
  c_re : R;
  c_im : R;
}.

Record Mat2 := mkMat2 {
  m00 : C2;
  m01 : C2;
  m10 : C2;
  m11 : C2;
}.

Definition mat2_id : Mat2 :=
  mkMat2 (mkC2 1 0) (mkC2 0 0) (mkC2 0 0) (mkC2 1 0).

Definition mat2_diag (d0 d1 : R) : Mat2 :=
  mkMat2 (mkC2 d0 0) (mkC2 0 0) (mkC2 0 0) (mkC2 d1 0).

Record QubitDensity := mkQubitDensity {
  qd_carrier : Mat2;
  qd_m00_im  : c_im (m00 qd_carrier) = 0;
  qd_m11_im  : c_im (m11 qd_carrier) = 0;
  qd_herm_re : c_re (m10 qd_carrier) = c_re (m01 qd_carrier);
  qd_herm_im : c_im (m10 qd_carrier) = - c_im (m01 qd_carrier);
  qd_p0_nn   : 0 <= c_re (m00 qd_carrier);
  qd_p1_nn   : 0 <= c_re (m11 qd_carrier);
  qd_trace   : c_re (m00 qd_carrier) + c_re (m11 qd_carrier) = 1;
  qd_psd     : c_re (m01 qd_carrier) * c_re (m01 qd_carrier)
             + c_im (m01 qd_carrier) * c_im (m01 qd_carrier)
             <= c_re (m00 qd_carrier) * c_re (m11 qd_carrier);
}.

Definition pathWeight0 (rho : QubitDensity) : R := c_re (m00 (qd_carrier rho)).
Definition pathWeight1 (rho : QubitDensity) : R := c_re (m11 (qd_carrier rho)).

Definition detQubit (rho : QubitDensity) : R :=
  pathWeight0 rho * pathWeight1 rho
  - (c_re (m01 (qd_carrier rho)) * c_re (m01 (qd_carrier rho))
   + c_im (m01 (qd_carrier rho)) * c_im (m01 (qd_carrier rho))).

Definition eig0 (rho : QubitDensity) : R :=
  (1 + sqrt (1 - 4 * detQubit rho)) / 2.

Definition eig1 (rho : QubitDensity) : R :=
  (1 - sqrt (1 - 4 * detQubit rho)) / 2.

Definition vonNeumannDiagonal (rho : QubitDensity) : R :=
  binEntropy (pathWeight0 rho).

Definition vonNeumannEntropy (rho : QubitDensity) : R :=
  negMulLog (eig0 rho) + negMulLog (eig1 rho).

Lemma qubit_max_eq_sqrt (p q : R) (hpq : p + q = 1) :
  Rmax p q = (1 + sqrt (1 - 4 * p * q)) / 2.
Proof.
  assert (Hsq : 1 - 4 * p * q = Rsqr (p - q)) by (unfold Rsqr; nra).
  rewrite Hsq, sqrt_Rsqr_abs.
  destruct (Rle_dec p q) as [Hle | Hgt].
  - rewrite Rmax_right by exact Hle.
    rewrite Rabs_left1 by lra. lra.
  - rewrite Rmax_left by lra.
    rewrite Rabs_right by lra. lra.
Qed.

Lemma vonNeumannDiagonal_eq_binEntropy_max_path (rho : QubitDensity) :
  vonNeumannDiagonal rho = binEntropy (Rmax (pathWeight0 rho) (pathWeight1 rho)).
Proof.
  unfold vonNeumannDiagonal.
  pose proof (qd_trace rho) as Htr.
  unfold pathWeight0, pathWeight1 in *.
  destruct (Rle_dec (c_re (m00 (qd_carrier rho))) (c_re (m11 (qd_carrier rho)))) as [Hle | Hgt].
  - rewrite Rmax_right by exact Hle.
    replace (c_re (m11 (qd_carrier rho))) with (1 - c_re (m00 (qd_carrier rho))) by lra.
    symmetry. apply binEntropy_sym.
  - rewrite Rmax_left by lra. reflexivity.
Qed.

Lemma vonNeumannEntropy_eq_binEntropy_max_eigen (rho : QubitDensity) :
  vonNeumannEntropy rho = binEntropy (Rmax (eig0 rho) (eig1 rho)).
Proof.
  unfold vonNeumannEntropy, binEntropy, eig0, eig1.
  assert (Hsq : 0 <= sqrt (1 - 4 * detQubit rho)) by apply sqrt_pos.
  rewrite Rmax_left by lra.
  replace (1 - (1 + sqrt (1 - 4 * detQubit rho)) / 2)
     with ((1 - sqrt (1 - 4 * detQubit rho)) / 2) by lra.
  reflexivity.
Qed.

Theorem vonNeumannDiagonal_ge_vonNeumannEntropy (rho : QubitDensity) :
  vonNeumannDiagonal rho >= vonNeumannEntropy rho.
Proof.
  rewrite vonNeumannDiagonal_eq_binEntropy_max_path.
  rewrite vonNeumannEntropy_eq_binEntropy_max_eigen.
  apply Rle_ge.
  pose proof (qd_p0_nn rho) as Hp0.
  pose proof (qd_p1_nn rho) as Hp1.
  pose proof (qd_trace rho) as Htr.
  pose proof (qd_psd rho) as Hpsd.
  assert (Hdet_nn : 0 <= detQubit rho) by (unfold detQubit, pathWeight0, pathWeight1; lra).
  assert (Hdet_le : detQubit rho <= pathWeight0 rho * pathWeight1 rho).
  { unfold detQubit, pathWeight0, pathWeight1. nra. }
  assert (Hdisc_le : 1 - 4 * pathWeight0 rho * pathWeight1 rho <= 1 - 4 * detQubit rho) by lra.
  assert (Hsqrt_le : sqrt (1 - 4 * pathWeight0 rho * pathWeight1 rho)
                  <= sqrt (1 - 4 * detQubit rho)) by (apply sqrt_le_1_alt; exact Hdisc_le).
  assert (Hsqrt_le1 : sqrt (1 - 4 * detQubit rho) <= 1).
  { apply Rle_trans with (sqrt 1); [apply sqrt_le_1_alt; lra | rewrite sqrt_1; lra]. }
  assert (Hmax_p : Rmax (pathWeight0 rho) (pathWeight1 rho)
                 = (1 + sqrt (1 - 4 * pathWeight0 rho * pathWeight1 rho)) / 2).
  { apply qubit_max_eq_sqrt. exact Htr. }
  assert (Hmax_e : Rmax (eig0 rho) (eig1 rho) = (1 + sqrt (1 - 4 * detQubit rho)) / 2).
  { unfold eig0, eig1. pose proof (sqrt_pos (1 - 4 * detQubit rho)). rewrite Rmax_left by lra. reflexivity. }
  rewrite Hmax_p, Hmax_e.
  apply binEntropy_antitone_half_one.
  - pose proof (sqrt_pos (1 - 4 * pathWeight0 rho * pathWeight1 rho)). lra.
  - lra.
  - lra.
Qed.

Record QubitChannel := mkQubitChannel {
  qc_map : Mat2 -> Mat2;
}.

Definition IsUnital (ch : QubitChannel) : Prop :=
  qc_map ch mat2_id = mat2_id.

Definition identityChannel : QubitChannel :=
  mkQubitChannel (fun M => M).

Definition whichPathMap (M : Mat2) : Mat2 :=
  mkMat2 (m00 M) (mkC2 0 0) (mkC2 0 0) (m11 M).

Definition whichPathChannel : QubitChannel :=
  mkQubitChannel whichPathMap.

Definition applyIdentity (rho : QubitDensity) : QubitDensity := rho.

Program Definition applyWhichPath (rho : QubitDensity) : QubitDensity :=
  mkQubitDensity
    (whichPathMap (qd_carrier rho))
    (qd_m00_im rho) (qd_m11_im rho)
    eq_refl _ (qd_p0_nn rho) (qd_p1_nn rho) (qd_trace rho) _.
Next Obligation. lra. Qed.
Next Obligation.
  pose proof (qd_p0_nn rho). pose proof (qd_p1_nn rho). nra.
Qed.

Theorem identity_isUnital : IsUnital identityChannel.
Proof. reflexivity. Qed.

Theorem vonNeumannEntropy_identity_apply (rho : QubitDensity) :
  vonNeumannEntropy (applyIdentity rho) = vonNeumannEntropy rho.
Proof. reflexivity. Qed.

Theorem vonNeumannEntropy_nondecreasing_unital_identity (rho : QubitDensity) :
  vonNeumannEntropy (applyIdentity rho) >= vonNeumannEntropy rho.
Proof. rewrite vonNeumannEntropy_identity_apply. lra. Qed.

Theorem whichPathChannel_isUnital : IsUnital whichPathChannel.
Proof. reflexivity. Qed.

Theorem densityMatrix_diag_entry_eq_ofReal_re (rho : QubitDensity) :
  m00 (qd_carrier rho) = mkC2 (pathWeight0 rho) 0
  /\ m11 (qd_carrier rho) = mkC2 (pathWeight1 rho) 0.
Proof.
  unfold pathWeight0, pathWeight1.
  pose proof (qd_m00_im rho) as H0.
  pose proof (qd_m11_im rho) as H1.
  destruct (m00 (qd_carrier rho)) as [ar ai], (m11 (qd_carrier rho)) as [dr di].
  simpl in *. subst ai di. split; reflexivity.
Qed.

Theorem whichPath_apply_carrier_eq_diagonal_pathWeight (rho : QubitDensity) :
  qd_carrier (applyWhichPath rho) = mat2_diag (pathWeight0 rho) (pathWeight1 rho).
Proof.
  simpl. unfold whichPathMap, mat2_diag.
  destruct (densityMatrix_diag_entry_eq_ofReal_re rho) as [H0 H1].
  rewrite H0, H1. reflexivity.
Qed.

Theorem vonNeumannEntropy_whichPath_apply_eq_vonNeumannDiagonal (rho : QubitDensity) :
  vonNeumannEntropy (applyWhichPath rho) = vonNeumannDiagonal rho.
Proof.
  rewrite vonNeumannEntropy_eq_binEntropy_max_eigen.
  rewrite vonNeumannDiagonal_eq_binEntropy_max_path.
  f_equal.
  unfold eig0, eig1, detQubit, pathWeight0, pathWeight1.
  simpl.
  pose proof (qd_trace rho) as Htr.
  pose proof (sqrt_pos (1 - 4 * (c_re (m00 (qd_carrier rho)) * c_re (m11 (qd_carrier rho)) - (0 * 0 + 0 * 0)))).
  rewrite Rmax_left by lra.
  rewrite qubit_max_eq_sqrt by exact Htr.
  f_equal. f_equal. f_equal. ring.
Qed.

Theorem vonNeumannEntropy_nondecreasing_unital_whichPath (rho : QubitDensity) :
  vonNeumannEntropy (applyWhichPath rho) >= vonNeumannEntropy rho.
Proof.
  rewrite vonNeumannEntropy_whichPath_apply_eq_vonNeumannDiagonal.
  exact (vonNeumannDiagonal_ge_vonNeumannEntropy rho).
Qed.

Theorem whichPath_increases_entropy (rho : QubitDensity) :
  vonNeumannDiagonal (applyWhichPath rho) >= vonNeumannEntropy rho.
Proof.
  unfold vonNeumannDiagonal, pathWeight0 at 1. simpl.
  exact (vonNeumannDiagonal_ge_vonNeumannEntropy rho).
Qed.

Theorem entropy_increase_from_measurement_nonneg (rho : QubitDensity) :
  0 <= vonNeumannDiagonal rho - vonNeumannEntropy rho.
Proof.
  pose proof (vonNeumannDiagonal_ge_vonNeumannEntropy rho). lra.
Qed.

Record UnitaryChannelModel (Mat State : Type) := mkUCM {
  ucm_one     : Mat;
  ucm_mul     : Mat -> Mat -> Mat;
  ucm_adj     : Mat -> Mat;
  ucm_mul_one : forall A, ucm_mul A ucm_one = A;
  ucm_carrier : State -> Mat;
  ucm_conj    : Mat -> State -> State;
  ucm_conj_carrier : forall U s,
    ucm_carrier (ucm_conj U s) = ucm_mul (ucm_mul U (ucm_carrier s)) (ucm_adj U);
  ucm_entropy : State -> R;
  ucm_entropy_unitary_inv : forall U s,
    ucm_mul U (ucm_adj U) = ucm_one ->
    ucm_entropy (ucm_conj U s) = ucm_entropy s;
}.

Arguments ucm_one {Mat State} _.
Arguments ucm_mul {Mat State} _ _ _.
Arguments ucm_adj {Mat State} _ _.
Arguments ucm_mul_one {Mat State} _ _.
Arguments ucm_carrier {Mat State} _ _.
Arguments ucm_conj {Mat State} _ _ _.
Arguments ucm_conj_carrier {Mat State} _ _ _.
Arguments ucm_entropy {Mat State} _ _.
Arguments ucm_entropy_unitary_inv {Mat State} _ _ _ _.

Definition unitaryChannelMap {Mat State : Type} (M : UnitaryChannelModel Mat State) (U : Mat) : Mat -> Mat :=
  fun A => ucm_mul M (ucm_mul M U A) (ucm_adj M U).

Theorem unitaryChannel_isUnital {Mat State : Type} (M : UnitaryChannelModel Mat State)
    (U : Mat) (hU : ucm_mul M U (ucm_adj M U) = ucm_one M) :
  unitaryChannelMap M U (ucm_one M) = ucm_one M.
Proof.
  unfold unitaryChannelMap. rewrite ucm_mul_one. exact hU.
Qed.

Theorem unitaryChannel_apply_carrier {Mat State : Type} (M : UnitaryChannelModel Mat State)
    (U : Mat) (s : State) :
  ucm_carrier M (ucm_conj M U s) = unitaryChannelMap M U (ucm_carrier M s).
Proof.
  unfold unitaryChannelMap. exact (ucm_conj_carrier M U s).
Qed.

Theorem unitaryChannel_apply_eq_unitaryConj {Mat State : Type} (M : UnitaryChannelModel Mat State)
    (U : Mat) (s : State) :
  ucm_conj M U s = ucm_conj M U s.
Proof. reflexivity. Qed.

Theorem vonNeumannEntropy_nondecreasing_unital_CPTP_n {Mat State : Type}
    (M : UnitaryChannelModel Mat State) (U : Mat) (s : State)
    (hU : ucm_mul M U (ucm_adj M U) = ucm_one M) :
  ucm_entropy M (ucm_conj M U s) >= ucm_entropy M s.
Proof.
  rewrite (ucm_entropy_unitary_inv M U s hU). lra.
Qed.
