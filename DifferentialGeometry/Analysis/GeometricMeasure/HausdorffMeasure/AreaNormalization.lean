/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Weighted
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.EuclideanNormalization

@[expose] public section

open Function MeasureTheory Module Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure

noncomputable section

private theorem realUnitBallVolume_div_eq_addHaarScalarFactor (d : ℕ) :
    realUnitBallVolume (d : ℝ) (Nat.cast_nonneg d) / (2 : ℝ≥0∞) ^ (d : ℝ) =
      (Measure.addHaarScalarFactor
        (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) := by
  have hreal :
      (normalizedHausdorffMeasureReal (X := EuclideanSpace ℝ (Fin d)) (d : ℝ)
        (Nat.cast_nonneg d) : Measure (EuclideanSpace ℝ (Fin d))) = volume := by
    ext s _
    exact congrArg (fun ν : OuterMeasure (EuclideanSpace ℝ (Fin d)) ↦ ν s)
      ((normalizedHausdorffMeasureReal_toOuterMeasure
        (X := EuclideanSpace ℝ (Fin d)) (Nat.cast_nonneg d)).trans
        (hausdorffOuterMeasure_euclidean_eq_volume d))
  have he : (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume := by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        (V := EuclideanSpace ℝ (Fin d)))
  have hball :
      normalizedHausdorffMeasureReal (X := EuclideanSpace ℝ (Fin d)) (d : ℝ)
        (Nat.cast_nonneg d) (Metric.ball 0 1) =
        (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) := by
    rw [hreal, he]
  rw [normalizedHausdorffMeasureReal, Measure.euclideanHausdorffMeasure_def,
    Measure.smul_apply, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul] at hball
  have hvol_pos :
      (0 : ℝ≥0∞) < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) :=
    Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one
  have hvol_lt :
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) < ∞ :=
    measure_ball_lt_top
  have hfactor_pos :
      (0 : ℝ≥0∞) <
        (Measure.addHaarScalarFactor
          (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hμH_eq :
      (Measure.addHaarScalarFactor
        (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) *
        (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) =
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) := by
    have := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦
      ν (Metric.ball 0 1)) he
    simpa only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul] using this
  have hμH_ne_zero :
      (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hμH_eq
    exact hvol_pos.ne' hμH_eq.symm
  have hμH_ne_top :
      (μH[d] : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball 0 1) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.mul_top hfactor_pos.ne'] at hμH_eq
    exact hvol_lt.ne hμH_eq.symm
  exact (ENNReal.mul_left_inj hμH_ne_zero hμH_ne_top).mp hball

theorem areaNormalization_eq_one (d : ℕ) :
    (realUnitBallVolume (d : ℝ) (Nat.cast_nonneg d) / (2 : ℝ≥0∞) ^ (d : ℝ)) /
      (Measure.addHaarScalarFactor
        (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) = 1 := by
  rw [realUnitBallVolume_div_eq_addHaarScalarFactor]
  have hpos :
      (0 : ℝ≥0∞) <
        (Measure.addHaarScalarFactor
          (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  exact ENNReal.div_self hpos.ne' ENNReal.coe_ne_top

theorem normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (d : ℕ) :
    normalizedHausdorffMeasureReal (X := X) (d : ℝ) (Nat.cast_nonneg d) = μHE[d] := by
  have hc : (Measure.addHaarScalarFactor
      (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]).ne'
  have hmul :
      realUnitBallVolume (d : ℝ) (Nat.cast_nonneg d) / (2 : ℝ≥0∞) ^ (d : ℝ) =
        (Measure.addHaarScalarFactor
          (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) := by
    calc
      realUnitBallVolume (d : ℝ) (Nat.cast_nonneg d) / (2 : ℝ≥0∞) ^ (d : ℝ) =
          ((realUnitBallVolume (d : ℝ) (Nat.cast_nonneg d) / (2 : ℝ≥0∞) ^ (d : ℝ)) /
            (Measure.addHaarScalarFactor
              (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞)) *
            (Measure.addHaarScalarFactor
              (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) :=
        (ENNReal.div_mul_cancel hc ENNReal.coe_ne_top).symm
      _ = (Measure.addHaarScalarFactor
          (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) := by
        rw [areaNormalization_eq_one d, one_mul]
  rw [normalizedHausdorffMeasureReal, Measure.euclideanHausdorffMeasure_def, hmul]
  ext s _
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

open AreaFormula

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace F] [BorelSpace F]

theorem pullback_withDensity_hausdorff_eq
    {s : Set E} {f : E → F} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hreg : ∀ x ∈ s, Injective (fderiv ℝ f x)) (hinj : InjOn f s)
    (w : F → ℝ≥0∞) :
    (((MeasureTheory.normalizedHausdorffMeasureReal (finrank ℝ E : ℝ)
        (Nat.cast_nonneg _) : Measure F).withDensity w).comap
        (s.domRestrict f)).map (Subtype.val : s → E) =
      (volume.restrict s).withDensity
        (fun x ↦ ENNReal.ofReal (areaJacobian f x) * w (f x)) := by
  rw [normalizedHausdorffMeasureReal_nat_eq_euclideanHausdorffMeasure,
    pullback_withDensity_areaJacobian_eq hs hf hreg hinj w,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

end

end DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure
