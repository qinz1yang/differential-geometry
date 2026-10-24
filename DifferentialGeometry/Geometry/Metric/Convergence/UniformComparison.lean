import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Convergence.Defs
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M]

theorem exists_uniform_inner_lower_of_tendsto
    {g : ℝ → SmoothRiemannianMetric I M}
    {L : ℕ → ℝ → SmoothRiemannianMetric I M}
    {θ Ex : ℝ} (hθ : 0 ≤ θ) (hEx : 0 < Ex)
    (hLeq : ∀ n, ∀ s ∈ Icc (-θ) 0, ∀ y (v : TangentSpace I y),
      (L n 0).inner y v v ≤ Ex * (L n s).inner y v v)
    {K : Set M}
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc (-θ) 0, ∀ y ∈ K,
      metricDerivNorm 0 (L n s) (g s) (g 0) y < ε) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s ∈ Icc (-θ) 0, ∀ y ∈ K,
      ∀ v : TangentSpace I y,
        lam * (g 0).inner y v v ≤ (L n s).inner y v v ∧
          lam * (g 0).inner y v v ≤ (g s).inner y v v := by
  set lam0 : ℝ := 3 / (4 * Ex) with hlam0
  have hlam0p : 0 < lam0 := by positivity
  obtain ⟨N, hN⟩ := hconv (min (1 / 4) (lam0 / 2)) (by positivity)
  refine ⟨lam0 / 2, by positivity, N, fun n hn s hs y hy v => ?_⟩
  have hsmall : ∀ r ∈ Icc (-θ) 0, |(L n r).inner y v v - (g r).inner y v v| ≤
      min (1 / 4) (lam0 / 2) * (g 0).inner y v v := by
    intro r hr
    have h1 := metricDifference_abs_le (L n r) (g r) (g 0) y v v
    have h2 : metricDerivNorm 0 (L n r) (g r) (g 0) y ≤ min (1 / 4) (lam0 / 2) :=
      (hN n hn r hr y hy).le
    rw [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (metric_inner_self_nonneg _ _ _))
  have hg0 : 0 ≤ (g 0).inner y v v := metric_inner_self_nonneg _ _ _
  have h0 := hsmall 0 ⟨by linarith, le_rfl⟩
  have hL0 : (3 / 4) * (g 0).inner y v v ≤ (L n 0).inner y v v := by
    have := (abs_le.mp h0).1
    have hm : min (1 / 4) (lam0 / 2) ≤ 1 / 4 := min_le_left _ _
    nlinarith
  have hexp' : (L n 0).inner y v v ≤ Ex * (L n s).inner y v v := hLeq n s hs y v
  have hLs : lam0 * (g 0).inner y v v ≤ (L n s).inner y v v := by
    have h3 : (3 / 4) * (g 0).inner y v v ≤ Ex * (L n s).inner y v v := hL0.trans hexp'
    rw [hlam0, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hs' := hsmall s hs
  constructor
  · nlinarith
  · have := (abs_le.mp hs').2
    have hm : min (1 / 4) (lam0 / 2) ≤ lam0 / 2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right hm hg0
    nlinarith

end CheegerGromovCompactness
end DifferentialGeometry
