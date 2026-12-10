(* SPDX-FileCopyrightText: 2026 Santosh Prabhu Shenbagamoorthy and Santhosh Shyamsundar *)
(* SPDX-License-Identifier: Apache-2.0 *)

(* ================================================================== *)
(*  UMST-Formal-Double-Slit: EpistemicMI.v                             *)
(*                                                                     *)
(*  Self-contained constructive Coq twin of Lean/EpistemicMI.lean      *)
(*  (all 13 theorems).                                                 *)
(* ================================================================== *)

From Stdlib Require Import Reals Lra RIneq Rpower.

Open Scope R_scope.

Inductive PathProbe : Type :=
  | PPNull
  | PPWhichPath.

Record PathMIState := mkPathMIState {
  pms_whichPathMI : R;
  pms_nn          : 0 <= pms_whichPathMI;
  pms_le_ln2      : pms_whichPathMI <= ln 2;
}.

Definition applyWhichPathMIState (rho : PathMIState) : PathMIState := rho.

Definition EpistemicMI (p : PathProbe) (rho : PathMIState) : R :=
  match p with
  | PPNull      => 0
  | PPWhichPath => pms_whichPathMI rho
  end.

Lemma ln2_pos : 0 < ln 2.
Proof. rewrite <- ln_1. apply ln_increasing; lra. Qed.

(* 1. epistemicMI_null *)
Theorem epistemicMI_null (rho : PathMIState) :
  EpistemicMI PPNull rho = 0.
Proof. reflexivity. Qed.

(* 2. epistemicMI_whichPath *)
Theorem epistemicMI_whichPath (rho : PathMIState) :
  EpistemicMI PPWhichPath rho = pms_whichPathMI rho.
Proof. reflexivity. Qed.

(* 3. epistemicMI_nonneg *)
Theorem epistemicMI_nonneg (p : PathProbe) (rho : PathMIState) :
  0 <= EpistemicMI p rho.
Proof. destruct p; simpl; [lra | exact (pms_nn rho)]. Qed.

(* 4. epistemicMI_le_log_two *)
Theorem epistemicMI_le_log_two (p : PathProbe) (rho : PathMIState) :
  EpistemicMI p rho <= ln 2.
Proof. destruct p; simpl; [left; exact ln2_pos | exact (pms_le_ln2 rho)]. Qed.

Definition epistemicMIBits (p : PathProbe) (rho : PathMIState) : R :=
  EpistemicMI p rho / ln 2.

Definition pathEntropyBits (rho : PathMIState) : R :=
  pms_whichPathMI rho / ln 2.

(* 5. epistemicMIBits_nonneg *)
Theorem epistemicMIBits_nonneg (p : PathProbe) (rho : PathMIState) :
  0 <= epistemicMIBits p rho.
Proof.
  unfold epistemicMIBits, Rdiv.
  apply Rmult_le_pos; [apply epistemicMI_nonneg | left; apply Rinv_0_lt_compat; exact ln2_pos].
Qed.

(* 6. epistemicMIBits_le_one *)
Theorem epistemicMIBits_le_one (p : PathProbe) (rho : PathMIState) :
  epistemicMIBits p rho <= 1.
Proof.
  unfold epistemicMIBits, Rdiv.
  pose proof (epistemicMI_le_log_two p rho) as Hle.
  pose proof ln2_pos as Hpos.
  apply Rmult_le_compat_r with (r := / ln 2) in Hle; [| left; apply Rinv_0_lt_compat; exact Hpos].
  rewrite Rinv_r in Hle by lra. exact Hle.
Qed.

(* 7. epistemicMIBits_null *)
Theorem epistemicMIBits_null (rho : PathMIState) :
  epistemicMIBits PPNull rho = 0.
Proof. unfold epistemicMIBits. simpl. unfold Rdiv. ring. Qed.

(* 8. epistemicMIBits_whichPath *)
Theorem epistemicMIBits_whichPath (rho : PathMIState) :
  epistemicMIBits PPWhichPath rho = pathEntropyBits rho.
Proof. reflexivity. Qed.

(* 9. epistemicMI_whichPath_apply *)
Theorem epistemicMI_whichPath_apply (rho : PathMIState) :
  EpistemicMI PPWhichPath (applyWhichPathMIState rho) = EpistemicMI PPWhichPath rho.
Proof. reflexivity. Qed.

Definition landauerBitEnergy (kB T : R) : R := kB * T * ln 2.

Definition epistemicLandauerCost (p : PathProbe) (rho : PathMIState) (kB T : R) : R :=
  epistemicMIBits p rho * landauerBitEnergy kB T.

Definition landauerCostDiagonal (rho : PathMIState) (kB T : R) : R :=
  pathEntropyBits rho * landauerBitEnergy kB T.

Lemma landauerBitEnergy_nonneg (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T) :
  0 <= landauerBitEnergy kB T.
Proof.
  unfold landauerBitEnergy.
  pose proof ln2_pos.
  apply Rmult_le_pos; [apply Rmult_le_pos; assumption | lra].
Qed.

(* 10. epistemicLandauerCost_nonneg *)
Theorem epistemicLandauerCost_nonneg (p : PathProbe) (rho : PathMIState)
    (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T) :
  0 <= epistemicLandauerCost p rho kB T.
Proof.
  unfold epistemicLandauerCost.
  apply Rmult_le_pos; [apply epistemicMIBits_nonneg | apply landauerBitEnergy_nonneg; assumption].
Qed.

(* 11. epistemicLandauerCost_le_landauerBitEnergy *)
Theorem epistemicLandauerCost_le_landauerBitEnergy (p : PathProbe) (rho : PathMIState)
    (kB T : R) (hkB : 0 <= kB) (hT : 0 <= T) :
  epistemicLandauerCost p rho kB T <= landauerBitEnergy kB T.
Proof.
  unfold epistemicLandauerCost.
  pose proof (epistemicMIBits_le_one p rho).
  pose proof (landauerBitEnergy_nonneg kB T hkB hT).
  nra.
Qed.

(* 12. epistemicLandauerCost_null *)
Theorem epistemicLandauerCost_null (rho : PathMIState) (kB T : R) :
  epistemicLandauerCost PPNull rho kB T = 0.
Proof. unfold epistemicLandauerCost. rewrite epistemicMIBits_null. ring. Qed.

(* 13. epistemicLandauerCost_whichPath *)
Theorem epistemicLandauerCost_whichPath (rho : PathMIState) (kB T : R) :
  epistemicLandauerCost PPWhichPath rho kB T = landauerCostDiagonal rho kB T.
Proof. reflexivity. Qed.
