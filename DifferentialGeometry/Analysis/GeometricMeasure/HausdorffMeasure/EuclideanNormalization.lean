/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric.SteinerSymmetry

@[expose] public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric

open DifferentialGeometry.Analysis.GeometricMeasure.Steiner

theorem isodiametric_volume_le (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A ≤
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero] using isodiametric_zero A
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  rw [ENNReal.rpow_natCast]
  by_cases hfin : ediam A = ∞
  · rw [hfin, ENNReal.top_div_of_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞),
      ENNReal.top_pow hn,
      ENNReal.mul_top (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne']
    exact le_top
  have hbounded : Bornology.IsBounded A := isBounded_iff_ediam_ne_top.mpr hfin
  obtain ⟨K, _, hdiam, hvol, hsym⟩ :=
    exists_centrally_symmetric_compact_replacement hbounded.isCompact_closure
  rw [ediam_closure] at hdiam
  calc
    volume A ≤ volume (closure A) := measure_mono subset_closure
    _ ≤ volume K := hvol
    _ ≤ realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam K / 2) ^ n :=
      volume_le_normalized_diameter_pow_of_neg_mem hnpos K hsym
    _ ≤ realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ n := by gcongr

end DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric

namespace MeasureTheory

open DifferentialGeometry.Analysis.GeometricMeasure.Isodiametric

theorem volume_le_hausdorffContentOuter_euclidean (n : ℕ) (δ : ℝ≥0∞) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure ≤
      hausdorffContentOuter (n : ℝ) (Nat.cast_nonneg n) δ := by
  rw [hausdorffContentOuter,
    OuterMeasure.smul_boundedBy (realUnitBallVolume_ne_top (n : ℝ) (Nat.cast_nonneg n))]
  apply OuterMeasure.le_boundedBy.mpr
  intro C
  change volume C ≤
    realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) *
      hausdorffCoverCost (n : ℝ) (Nat.cast_nonneg n) δ C
  by_cases hC : ediam C < δ
  · rw [hausdorffCoverCost,
      extend_eq (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ (n : ℝ)) (s := C) hC]
    exact isodiametric_volume_le n C
  · rw [hausdorffCoverCost,
      extend_eq_top (m := fun C (_ : ediam C < δ) => (ediam C / 2) ^ (n : ℝ)) (s := C) hC,
      ENNReal.mul_top (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne']
    exact le_top

theorem hausdorffContentOuter_euclidean_eq_volume (n : ℕ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    hausdorffContentOuter (X := EuclideanSpace ℝ (Fin n)) (n : ℝ) (Nat.cast_nonneg n) δ =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero] using hausdorffContentOuter_euclidean_zero_eq_volume hδ
  exact le_antisymm (hausdorffContentOuter_euclidean_le_volume (Nat.pos_of_ne_zero hn) hδ)
    (volume_le_hausdorffContentOuter_euclidean n δ)

theorem hausdorffOuterMeasure_euclidean_eq_volume (n : ℕ) :
    hausdorffOuterMeasure (X := EuclideanSpace ℝ (Fin n)) (n : ℝ) (Nat.cast_nonneg n) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toOuterMeasure := by
  rw [hausdorffOuterMeasure]
  refine le_antisymm (iSup_le fun δ => iSup_le fun hδ =>
    (hausdorffContentOuter_euclidean_eq_volume n hδ).le) ?_
  apply le_iSup_of_le 1
  apply le_iSup_of_le (by norm_num : (0 : ℝ≥0∞) < 1)
  exact (hausdorffContentOuter_euclidean_eq_volume n (by norm_num : (0 : ℝ≥0∞) < 1)).ge

theorem hausdorffContent_eq_volume (n : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A = hausdorffOuterValue (n : ℝ) (Nat.cast_nonneg n) A ∧
      hausdorffOuterValue (n : ℝ) (Nat.cast_nonneg n) A =
        hausdorffContent (n : ℝ) (Nat.cast_nonneg n) δ A := by
  simp [hausdorffOuterValue, hausdorffContent,
    hausdorffOuterMeasure_euclidean_eq_volume,
    hausdorffContentOuter_euclidean_eq_volume n hδ]

end MeasureTheory
