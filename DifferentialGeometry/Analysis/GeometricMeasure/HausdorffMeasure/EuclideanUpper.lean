/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Integration.Measure.Lebesgue.OuterUniqueness
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open Filter Metric Set MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

private theorem outerMeasure_le_of_small_closedBall_le
    {E : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasBesicovitchCovering E]
    (μ : OuterMeasure E) (ν : Measure E) [SFinite ν] [ν.OuterRegular]
    {R : ℝ} (hR : 0 < R)
    (hball : ∀ x r, 0 < r → r < R → μ (closedBall x r) ≤ ν (closedBall x r)) :
    μ ≤ ν.toOuterMeasure := by
  intro s
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨t, r, ht, _, hr, hcover, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le ν
      (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne') (fun _ => Ioo 0 R) s
      (by
        intro x hx δ hδ
        have hmin : 0 < min R δ := lt_min hR hδ
        refine ⟨min R δ / 2, ⟨half_pos hmin, ?_⟩, half_pos hmin, ?_⟩
        · exact (half_lt_self hmin).trans_le (min_le_left _ _)
        · exact (half_lt_self hmin).trans_le (min_le_right _ _))
  let _ : Countable t := ht.to_subtype
  calc
    μ s ≤ μ (⋃ x ∈ t, closedBall x (r x)) := measure_mono hcover
    _ = μ (⋃ x : t, closedBall (x : E) (r x)) := by rw [biUnion_eq_iUnion]
    _ ≤ ∑' x : t, μ (closedBall (x : E) (r x)) := measure_iUnion_le _
    _ ≤ ∑' x : t, ν (closedBall (x : E) (r x)) :=
      ENNReal.tsum_le_tsum fun x => hball x (r x) (hr x x.property).1 (hr x x.property).2
    _ ≤ ν s + ε := hsum

private theorem realUnitBallVolume_nat_eq (n : ℕ) :
    realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) =
      ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
  have hpow : Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring
  rw [realUnitBallVolume, hpow]

private theorem ediam_closedBall_le_ofReal_twice
    {E : Type*} [PseudoMetricSpace E] (x : E) (r : ℝ) :
    ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := by
  apply ediam_le_of_forall_dist_le
  intro u hu v hv
  calc
    dist u v ≤ dist u x + dist x v := dist_triangle _ _ _
    _ ≤ r + r := add_le_add hu (by simpa only [mem_closedBall, dist_comm] using hv)
    _ = 2 * r := (two_mul r).symm

theorem hausdorffContent_closedBall_le_volume
    {n : ℕ} (hn : 0 < n) {δ : ℝ≥0∞} (x : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hsmall : ENNReal.ofReal (2 * r) < δ) :
    hausdorffContentOuter (n : ℝ) (Nat.cast_nonneg n) δ (closedBall x r) ≤
      volume (closedBall x r) := by
  have hd := ediam_closedBall_le_ofReal_twice x r
  have hrad : ediam (closedBall x r) / 2 ≤ ENNReal.ofReal r := by
    apply (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr
    calc
      ediam (closedBall x r) ≤ ENNReal.ofReal (2 * r) := hd
      _ = ENNReal.ofReal r * 2 := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_comm]
  have hcost : hausdorffCoverCost (n : ℝ) (Nat.cast_nonneg n) δ (closedBall x r) =
      (ediam (closedBall x r) / 2) ^ (n : ℝ) :=
    extend_eq (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ (n : ℝ))
      (s := closedBall x r) (hd.trans_lt hsmall)
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [hausdorffContentOuter, smul_apply, smul_eq_mul,
    EuclideanSpace.volume_closedBall, Fintype.card_fin, realUnitBallVolume_nat_eq, mul_comm]
  have hle : OuterMeasure.boundedBy
        (hausdorffCoverCost (n : ℝ) (Nat.cast_nonneg n) δ) (closedBall x r) ≤
      ENNReal.ofReal r ^ n :=
    (OuterMeasure.boundedBy_le _).trans (by
      rw [hcost, ENNReal.rpow_natCast]
      exact pow_le_pow_left' hrad n)
  gcongr

theorem hausdorffContentOuter_euclidean_le_volume
    {n : ℕ} (hn : 0 < n) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := EuclideanSpace ℝ (Fin n)) (n : ℝ) (Nat.cast_nonneg n) δ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure := by
  obtain ⟨d, _, hd, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hdpos : 0 < d := ENNReal.ofReal_pos.mp hd
  apply outerMeasure_le_of_small_closedBall_le _ volume (R := d / 2) (half_pos hdpos)
  intro x r hr hrd
  apply hausdorffContent_closedBall_le_volume hn x
  exact (ENNReal.ofReal_lt_ofReal_iff hdpos).mpr (by linarith) |>.trans hdδ

theorem hausdorffOuterMeasure_euclidean_le_volume
    {n : ℕ} (hn : 0 < n) :
    hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin n)) (n : ℝ) (Nat.cast_nonneg n) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure := by
  rw [hausdorffOuterMeasure]
  exact iSup_le fun δ => iSup_le fun hδ => hausdorffContentOuter_euclidean_le_volume hn hδ

end MeasureTheory
