import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.Deriv.Add
import DifferentialGeometry.Analysis.ODE.Flow.Planar.SmoothGlobalFlow
import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_globalIntegralCurve_of_eq_const_off_compact
    {v : E → E} (hv : ContDiff ℝ ∞ v) (c : E)
    (hc : HasCompactSupport (fun x ↦ v x - c)) (x : E) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t : ℝ, HasDerivAt γ (v (γ t)) t := by
  obtain ⟨γ, h0, hγ⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_globalIntegralCurve_of_hasCompactSupport_sub_const
      v (hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)) c hc x
  refine ⟨γ, h0, fun t ↦ ?_⟩
  have hOrd := isMIntegralCurveOn_iff_isIntegralCurveOn.mp (hγ.isMIntegralCurveOn Set.univ)
  exact (hOrd t (Set.mem_univ t)).hasDerivAt Filter.univ_mem

theorem exists_smoothFlow_of_eq_const_off_compact
    {v : E → E} (hv : ContDiff ℝ ∞ v) (c : E)
    (hc : HasCompactSupport (fun x ↦ v x - c)) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞,
      ContDiff ℝ ∞ (fun p : ℝ × E ↦ D p.1 p.2) ∧
      (∀ x t, HasDerivAt (fun r ↦ D r x) (v (D t x)) t) ∧
      D 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
      (∀ s t, D (s + t) = (D s).trans (D t)) ∧
      ∀ t, (D t).symm = D (-t) :=
  exists_smoothFlow_of_globalIntegralCurves hv
    (exists_globalIntegralCurve_of_eq_const_off_compact hv c hc)

end DifferentialGeometry.Analysis
