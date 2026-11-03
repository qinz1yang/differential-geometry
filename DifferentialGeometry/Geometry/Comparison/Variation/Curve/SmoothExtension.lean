module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Variation

theorem exists_contMDiff_eqOn_of_contMDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {γ : ℝ → X} {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Ioo (a - r) (b + r))) :
    ∃ η : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ η ∧
      EqOn η γ (Ioo (a - r / 2) (b + r / 2)) := by
  set m := (a + b) / 2 with hm
  let χ : ContDiffBump m := ⟨(b - a) / 2 + r / 2, (b - a) / 2 + r, by linarith, by linarith⟩
  let f : ℝ → ℝ := fun s => m + χ s * (s - m)
  have hfd : ContDiff ℝ ∞ f :=
    contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const))
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := hfd.contMDiff
  have hfU (s : ℝ) : f s ∈ Ioo (a - r) (b + r) := by
    have hball : dist (f s) m < (b - a) / 2 + r := by
      by_cases hs : dist s m < (b - a) / 2 + r
      · change dist (m + χ s * (s - m)) m < _
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg χ.nonneg]
        have hbound : χ s * |s - m| ≤ |s - m| :=
          (mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)).trans_eq (one_mul _)
        exact hbound.trans_lt (by simpa only [Real.dist_eq] using hs)
      · have hχ : χ s = 0 := χ.zero_of_le_dist (not_lt.mp hs)
        simp only [f, hχ, zero_mul, add_zero, dist_self]
        linarith
    rw [Real.dist_eq, abs_lt] at hball
    constructor <;> linarith [hball.1, hball.2, hm]
  refine ⟨γ ∘ f, hγ.comp_contMDiff hf hfU, fun s hs => ?_⟩
  have hin : s ∈ Metric.closedBall m ((b - a) / 2 + r / 2) := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2, hm]
  change γ (m + χ s * (s - m)) = γ s
  rw [χ.one_of_mem_closedBall hin, one_mul, add_sub_cancel]

end DifferentialGeometry.Geometry.Riemannian.Variation
