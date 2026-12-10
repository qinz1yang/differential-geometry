module

public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeAtInfinityApplications
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeLimitProperties

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation


universe u

theorem exists_complete_proper_cone_at_infinity_of_fourPointComparison_zero
    {Y : Type u} [mY : MetricSpace Y] [ProperSpace Y]
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (@RadialConeData C mC o) ∧
      @CompleteSpace C mC.toUniformSpace ∧ @ProperSpace C mC.toPseudoMetricSpace ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApproximation.KleinerLottApprox Y C (mY.rescale R⁻¹ (inv_pos.mpr hR)) mC q o ε) := by
  obtain ⟨C, mC, o, hH, hP, hc, -, -, -, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero hcomp hsegments q
  refine ⟨C, mC, o, hH, hc, hP, fun ε hε hε1 => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hK ε hε hε1
  exact ⟨max R₀ 1, lt_max_of_lt_right one_pos,
    fun R hR hle => hR₀ R hR ((le_max_left _ _).trans hle)⟩

theorem exists_complete_proper_cone_at_infinity_of_innerProductSpace {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (q : V) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (@RadialConeData C mC o) ∧
      @CompleteSpace C mC.toUniformSpace ∧ @ProperSpace C mC.toPseudoMetricSpace ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApproximation.KleinerLottApprox V C ((inferInstance : MetricSpace V).rescale R⁻¹
          (inv_pos.mpr hR)) mC q o ε) :=
  exists_complete_proper_cone_at_infinity_of_fourPointComparison_zero
    Comparison.fourPointComparison_zero_of_innerProductSpace exists_affine_segment q

end DifferentialGeometry.Geometry.Metric.Approximation
