module

public import DifferentialGeometry.Geometry.Comparison.RayChordInnerProduct
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeAtInfinity
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation


universe u

theorem exists_kleinerLottApprox_rescale_ge_of_fourPointComparison_zero
    {Y : Type u} [mY : MetricSpace Y] [ProperSpace Y]
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (T : ℝ) :
    ∃ R : ℝ, ∃ hR : 0 < R, T ≤ R ∧
      ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (@RadialConeData C mC o) ∧
        Nonempty (@KleinerLottApproximation.KleinerLottApprox Y C (mY.rescale R⁻¹ (inv_pos.mpr hR)) mC q o ε) := by
  obtain ⟨C, mC, o, hH, -, hK⟩ :=
    exists_cone_at_infinity_of_fourPointComparison_zero hcomp hsegments q
  obtain ⟨R₀, hR₀⟩ := hK ε hε hε1
  have hpos : 0 < max (max R₀ T) 1 := lt_max_of_lt_right one_pos
  exact ⟨max (max R₀ T) 1, hpos, le_max_of_le_left (le_max_right _ _), C, mC, o, hH,
    hR₀ _ hpos (le_max_of_le_left (le_max_left _ _))⟩

theorem exists_affine_segment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
    ∃ f : Icc (0 : ℝ) 1 → V, Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧
      f ⟨1, by norm_num⟩ = b ∧ ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  refine ⟨fun t => AffineMap.lineMap a b (t : ℝ),
    (AffineMap.lineMap_continuous).comp continuous_subtype_val, AffineMap.lineMap_apply_zero a b,
    AffineMap.lineMap_apply_one a b, fun s t => ?_⟩
  rw [dist_lineMap_lineMap, mul_comm, Subtype.dist_eq]

theorem exists_cone_at_infinity_of_innerProductSpace {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (q : V) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (@RadialConeData C mC o) ∧
      @ProperSpace C mC.toPseudoMetricSpace ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApproximation.KleinerLottApprox V C ((inferInstance : MetricSpace V).rescale R⁻¹
          (inv_pos.mpr hR)) mC q o ε) :=
  exists_cone_at_infinity_of_fourPointComparison_zero Comparison.fourPointComparison_zero_of_innerProductSpace
    exists_affine_segment q

end DifferentialGeometry.Geometry.Metric.Approximation
