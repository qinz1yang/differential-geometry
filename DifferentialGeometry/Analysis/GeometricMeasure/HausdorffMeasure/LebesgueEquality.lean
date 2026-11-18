/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.EuclideanNormalization

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

theorem volume_eq_hausdorffOuterMeasure_euclidean
    (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A = hausdorffOuterMeasure (n : ℝ) (Nat.cast_nonneg n) A ∧
      hausdorffOuterMeasure (n : ℝ) (Nat.cast_nonneg n) A =
        hausdorffContent (n : ℝ) (Nat.cast_nonneg n) (ENNReal.ofReal δ) A := by
  simpa only [hausdorffOuterValue] using
    hausdorffContent_eq_volume n (ENNReal.ofReal_pos.mpr hδ) A

theorem isodiametric_inequality
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A ≤ realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * (ediam A / 2) ^ n := by
  simpa only [ENNReal.rpow_natCast] using Isodiametric.isodiametric_volume_le n A

end DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
