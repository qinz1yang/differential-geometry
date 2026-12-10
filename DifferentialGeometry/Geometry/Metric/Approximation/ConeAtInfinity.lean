module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.RadialConeIdentities
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem _root_.DifferentialGeometry.Geometry.Metric.RadialConeData.nonempty_kleinerLottApprox_rescale_self {C : Type*} [mC : MetricSpace C]
    {o : C} (H : RadialConeData o) (R : ℝ) (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    Nonempty (@KleinerLottApproximation.KleinerLottApprox C C (mC.rescale R⁻¹ (inv_pos.mpr hR)) mC o o ε) := by
  let t : ℝ≥0 := ⟨R⁻¹, (inv_pos.mpr hR).le⟩
  have ht : t ≠ 0 := by
    intro h
    have h' := congrArg (fun s : ℝ≥0 => (s : ℝ)) h
    simp only [NNReal.coe_zero, t] at h'
    exact (inv_pos.mpr hR).ne' h'
  have hdist (x y : C) : dist (H.map t x) (H.map t y) =
      @dist C (mC.rescale R⁻¹ (inv_pos.mpr hR)).toDist x y := by
    rw [MetricSpace.rescale_dist, H.similarity]
    rfl
  refine ⟨@KleinerLottApproximation.KleinerLottApprox.mk C C (mC.rescale R⁻¹ (inv_pos.mpr hR)) mC o o ε hε hε1
    (H.map t) (H.map_apex t) ?_ ?_⟩
  · intro x _ x' _
    rw [hdist, sub_self, abs_zero]
    exact hε.le
  · intro y hy
    have hmem : y ∈ H.map t '' @Metric.ball C (mC.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace
        o ε⁻¹ := by
      refine ⟨H.map t⁻¹ y, ?_, H.map_map_inv ht y⟩
      change @dist C (mC.rescale R⁻¹ (inv_pos.mpr hR)).toDist (H.map t⁻¹ y) o < ε⁻¹
      rw [← hdist, H.map_map_inv ht, H.map_apex]
      linarith
    rw [infDist_zero_of_mem hmem]
    exact hε.le

theorem exists_kleinerLottApprox_rescale_point_of_isBounded {N : Type*} [mN : MetricSpace N]
    (n : N) (hb : Bornology.IsBounded (univ : Set N)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApproximation.KleinerLottApprox N PUnit (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n PUnit.unit ε) := by
  refine ⟨Metric.diam (univ : Set N) / ε, fun R hR hR₀ => ?_⟩
  refine ⟨@KleinerLottApproximation.KleinerLottApprox.mk N PUnit (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n PUnit.unit ε hε hε1
    (fun _ => PUnit.unit) rfl ?_ ?_⟩
  · intro x _ x' _
    rw [dist_self, zero_sub, abs_neg, MetricSpace.rescale_dist,
      abs_of_nonneg (mul_nonneg (inv_pos.mpr hR).le dist_nonneg)]
    have hd : dist x x' ≤ Metric.diam (univ : Set N) :=
      Metric.dist_le_diam_of_mem hb (mem_univ x) (mem_univ x')
    have hdR : Metric.diam (univ : Set N) ≤ ε * R := by
      rw [div_le_iff₀ hε] at hR₀
      linarith
    rw [inv_mul_le_iff₀ hR]
    linarith
  · intro y _
    have hmem : y ∈ (fun _ : N => PUnit.unit) ''
        @Metric.ball N (mN.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace n ε⁻¹ :=
      ⟨n, @Metric.mem_ball_self N (mN.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace _ _
        (inv_pos.mpr hε), Subsingleton.elim _ _⟩
    rw [infDist_zero_of_mem hmem]
    exact hε.le

theorem exists_kleinerLottApprox_rescale_point_of_compactSpace {N : Type*} [mN : MetricSpace N]
    [CompactSpace N] (n : N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApproximation.KleinerLottApprox N PUnit (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n PUnit.unit ε) :=
  exists_kleinerLottApprox_rescale_point_of_isBounded n isCompact_univ.isBounded hε hε1

def _root_.DifferentialGeometry.Geometry.Metric.RadialConeData.punit : RadialConeData PUnit.unit where
  map _ _ := PUnit.unit
  map_zero _ := rfl
  map_one _ := Subsingleton.elim _ _
  dist_sq _ _ _ _ := by simp [radialConeKernel]

end DifferentialGeometry.Geometry.Metric.Approximation
