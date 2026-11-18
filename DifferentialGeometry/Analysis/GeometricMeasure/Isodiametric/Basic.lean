/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.EuclideanUpper

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric

theorem exists_compact_superset_same_ediam
    {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))} (hA : Bornology.IsBounded A) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ A ⊆ K ∧
      ediam K = ediam A ∧ volume A ≤ volume K :=
  ⟨closure A, hA.isCompact_closure, subset_closure, ediam_closure A,
    measure_mono subset_closure⟩

theorem subset_closedBall_half_diam_of_neg_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}
    (hA : Bornology.IsBounded A) (hneg : ∀ x ∈ A, -x ∈ A) :
    A ⊆ closedBall 0 (diam A / 2) := by
  intro x hx
  have hdist := dist_le_diam_of_mem hA hx (hneg x hx)
  rw [dist_eq_norm_sub, sub_neg_eq_add, ← two_smul ℝ, norm_smul] at hdist
  norm_num at hdist
  rw [mem_closedBall, dist_zero_right]
  linarith

theorem volume_le_normalized_diameter_pow_of_neg_mem
    {n : ℕ} (hn : 0 < n) (A : Set (EuclideanSpace ℝ (Fin n)))
    (hneg : ∀ x ∈ A, -x ∈ A) :
    volume A ≤
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ n := by
  by_cases hfin : ediam A = ∞
  · rw [hfin, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      ENNReal.top_pow hn.ne',
      ENNReal.mul_top (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne']
    exact le_top
  have hA : Bornology.IsBounded A := isBounded_iff_ediam_ne_top.mpr hfin
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hball : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (diam A / 2)) =
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal (diam A / 2) ^ n := by
    have hpow : Real.pi ^ ((n : ℝ) / 2) = Real.sqrt Real.pi ^ n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
      congr 1
      ring
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, realUnitBallVolume, hpow, mul_comm]
  calc
    volume A ≤ volume (closedBall 0 (diam A / 2)) :=
      measure_mono (subset_closedBall_half_diam_of_neg_mem hA hneg)
    _ = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal (diam A / 2) ^ n :=
      hball
    _ = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ n := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_ofNat, diam, ENNReal.ofReal_toReal hfin]

theorem hausdorffContentOuter_euclidean_one_eq_volume
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := EuclideanSpace ℝ (Fin 1)) 1 zero_le_one δ =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).toOuterMeasure := by
  refine le_antisymm (by
    simpa only [Nat.cast_one] using
      (hausdorffContentOuter_euclidean_le_volume (n := 1) (by decide) hδ)) ?_
  rw [hausdorffContentOuter, OuterMeasure.smul_boundedBy (realUnitBallVolume_ne_top 1 zero_le_one)]
  apply OuterMeasure.le_boundedBy.mpr
  intro C
  change volume C ≤ realUnitBallVolume 1 zero_le_one * hausdorffCoverCost 1 zero_le_one δ C
  by_cases hC : ediam C < δ
  · rw [hausdorffCoverCost,
      extend_eq (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ (1 : ℝ)) (s := C) hC]
    rw [realUnitBallVolume_one, ENNReal.rpow_one,
      ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (OrthonormalBasis.singleton (Fin 1) ℝ).repr
    calc
      volume C = volume (e ⁻¹' C) :=
        (e.measurePreserving.measure_preimage_emb
          e.toHomeomorph.toMeasurableEquiv.measurableEmbedding C).symm
      _ ≤ ediam (e ⁻¹' C) := Real.volume_le_diam _
      _ = ediam C := e.toIsometryEquiv.ediam_preimage C
  · simp [hausdorffCoverCost, extend, hC, realUnitBallVolume_one]

theorem volume_euclidean_zero_univ :
    volume (univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
  have hu : ({0} : Set (EuclideanSpace ℝ (Fin 0))) = univ :=
    (singleton_nonempty 0).eq_univ
  rw [← hu, ← normalizedHausdorffMeasure_euclidean 0,
    normalizedHausdorffMeasure_zero_singleton]

theorem isodiametric_zero (A : Set (EuclideanSpace ℝ (Fin 0))) :
    volume A ≤ realUnitBallVolume 0 le_rfl * (ediam A / 2) ^ (0 : ℝ) := by
  simpa only [realUnitBallVolume_zero, ENNReal.rpow_zero, mul_one,
    volume_euclidean_zero_univ] using
    (measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin 0)))) (subset_univ A))

theorem hausdorffContentOuter_euclidean_zero_eq_volume
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := EuclideanSpace ℝ (Fin 0)) 0 le_rfl δ =
      (volume : Measure (EuclideanSpace ℝ (Fin 0))).toOuterMeasure := by
  have hcost (C : Set (EuclideanSpace ℝ (Fin 0))) :
      hausdorffCoverCost 0 le_rfl δ C = 1 := by
    have hC : C.Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    simp [hausdorffCoverCost, extend, hC.ediam_eq, hδ]
  rw [hausdorffContentOuter, realUnitBallVolume_zero, one_smul]
  apply le_antisymm
  · intro C
    rcases C.eq_empty_or_nonempty with rfl | hC
    · simp
    · rw [hC.eq_univ]
      change OuterMeasure.boundedBy (hausdorffCoverCost 0 le_rfl δ) univ ≤ volume univ
      rw [volume_euclidean_zero_univ]
      exact (OuterMeasure.boundedBy_le _).trans_eq (hcost _)
  · apply OuterMeasure.le_boundedBy.mpr
    intro C
    rw [hcost]
    change volume C ≤ 1
    exact (measure_mono (subset_univ C)).trans_eq volume_euclidean_zero_univ

theorem hausdorffContent_eq_volume_zero_one {n : ℕ} (hn : n ≤ 1)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A = hausdorffOuterValue (n : ℝ) (Nat.cast_nonneg n) A ∧
      hausdorffOuterValue (n : ℝ) (Nat.cast_nonneg n) A =
        hausdorffContent (n : ℝ) (Nat.cast_nonneg n) δ A := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · simp [hausdorffOuterValue, hausdorffContent,
      hausdorffOuterMeasure_euclidean_zero_eq_volume,
      hausdorffContentOuter_euclidean_zero_eq_volume hδ]
  · simp [hausdorffOuterValue, hausdorffContent,
      hausdorffOuterMeasure_euclidean_one_eq_volume,
      hausdorffContentOuter_euclidean_one_eq_volume hδ]

end DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric
