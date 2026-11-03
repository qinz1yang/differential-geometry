module

public import DifferentialGeometry.Geometry.Collapse.RankStrataApplications
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeAtInfinityApplications
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeLimitProperties

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace DifferentialGeometry.MetricGeometry

open DifferentialGeometry.Geometry.Comparison.Toponogov

universe u

theorem exists_cone_at_infinity_of_cone_at_infinity
    {Y : Type u} [mY : MetricSpace Y] [ProperSpace Y]
    (hcomp : fourPointComparison 0 (univ : Set Y))
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C),
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApprox Y C (mY.rescale R⁻¹ (inv_pos.mpr hR)) mC q o ε)) ∧
      ∃ (C' : Type u) (mC' : MetricSpace C') (o' : C'), Nonempty (RadialConeData o') ∧
        ProperSpace C' ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
          Nonempty (@KleinerLottApprox C C' (mC.rescale R⁻¹ (inv_pos.mpr hR)) mC' o o' ε) := by
  obtain ⟨C, mC, o, -, hCp, -, hCseg, hCcomp, -, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero hcomp hsegments q
  exact ⟨C, mC, o, hK, exists_cone_at_infinity_of_fourPointComparison_zero hCcomp hCseg o⟩

theorem exists_cone_at_infinity_package_of_innerProductSpace {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (q : V) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
      ProperSpace C ∧ CompleteSpace C ∧
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
      fourPointComparison 0 (univ : Set C) ∧ dimH (univ : Set C) ≤ Module.finrank ℝ V ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApprox V C ((inferInstance : MetricSpace V).rescale R⁻¹
          (inv_pos.mpr hR)) mC q o ε) := by
  obtain ⟨C, mC, o, hH, hp, hc, hseg, hcompC, hdim, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero
      fourPointComparison_zero_of_innerProductSpace exists_affine_segment q
  exact ⟨C, mC, o, hH, hp, hc, hseg, hcompC, hdim.trans (Real.dimH_univ_eq_finrank V).le, hK⟩

theorem exists_eventually_scaledSplittingRank_le_two_of_dimH_le_two :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type u) [mY : MetricSpace Y] [ProperSpace Y],
      fourPointComparison 0 (univ : Set Y) →
      (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) →
      dimH (univ : Set Y) ≤ 2 → ∀ (q : Y) (β : ℕ → ℝ), β 3 ≤ η →
        ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
          @scaledSplittingRank.{u, u} Y mY (fun _ => R)
            (fun _ => hR) β q ≤ 2 := by
  obtain ⟨η, hη, hη10, hex⟩ :=
    DifferentialGeometry.Geometry.Collapse.exists_uniform_scaled_rank_bound_of_model.{u, u}
  refine ⟨η, hη, fun Y mY _ hcomp hseg hdim q β hβ => ?_⟩
  obtain ⟨C, mC, o, -, -, hCc, hCseg, hCcomp, hCdim, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero hcomp hseg q
  obtain ⟨R₀, hR₀⟩ := hK η hη (by linarith)
  refine ⟨R₀, fun R hR hRR => ?_⟩
  obtain ⟨f⟩ := hR₀ R hR hRR
  exact @hex Y mY (fun _ => R) (fun _ => hR) q C mC hCc o hCseg (hCdim.trans hdim) hCcomp η β
    le_rfl hβ f

end DifferentialGeometry.MetricGeometry
