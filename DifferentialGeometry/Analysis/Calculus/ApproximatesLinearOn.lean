module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

theorem ApproximatesLinearOn.fderiv_sub_le
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {A : E →L[𝕜] F} {s : Set E} {c : NNReal} {x : E}
    (hf : ApproximatesLinearOn f A s c) (hs : s ∈ nhds x)
    (hfd : DifferentiableAt 𝕜 f x) :
    ‖fderiv 𝕜 f x - A‖ ≤ (c : Real) := by
  have hres : HasFDerivAt (f - (A : E → F))
      (fderiv 𝕜 f x - A) x := by
    simpa only [Pi.sub_apply] using hfd.hasFDerivAt.sub A.hasFDerivAt
  exact hres.le_of_lipschitzOn hs hf.lipschitzOnWith

namespace DifferentialGeometry.Analysis.Calculus

open Set Metric
open scoped NNReal

theorem approximatesLinearOn_of_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → E} {s : Set E} (hs : Convex ℝ s) (hd : ∀ y ∈ s, DifferentiableAt ℝ u y)
    (hD : ∀ y ∈ s, ‖fderiv ℝ u y‖ ≤ 1 / 2) :
    ApproximatesLinearOn (fun y => y + u y) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) :
      E →L[ℝ] E) s (1 / 2 : ℝ≥0) := by
  intro x hx y hy
  have h := hs.norm_image_sub_le_of_norm_fderiv_le hd hD hy hx
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply, hcoe]
  have : x + u x - (y + u y) - (x - y) = u x - u y := by abel
  rw [this]
  exact h

theorem exists_preimage_of_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u : E → E} {y₀ : E} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ y ∈ closedBall y₀ ε, DifferentiableAt ℝ u y)
    (hD : ∀ y ∈ closedBall y₀ ε, ‖fderiv ℝ u y‖ ≤ 1 / 2) (h0 : ‖u y₀‖ ≤ ε / 2) :
    ∃ y ∈ closedBall y₀ ε, y + u y = y₀ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨y₀, mem_closedBall_self hε.le, Subsingleton.elim _ _⟩
  · have hf := approximatesLinearOn_of_fderiv (convex_closedBall y₀ ε) hd hD
    have hS := hf.surjOn_closedBall_of_nonlinearRightInverse
      (ContinuousLinearEquiv.refl ℝ E).toNonlinearRightInverse hε.le subset_rfl
    have hN : (((ContinuousLinearEquiv.refl ℝ E).toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) = 1 := by
      simp [ContinuousLinearEquiv.toNonlinearRightInverse]
    rw [hN] at hS
    have hmem : y₀ ∈ closedBall (y₀ + u y₀) (((1 : ℝ)⁻¹ - ((1 / 2 : ℝ≥0) : ℝ)) * ε) := by
      rw [mem_closedBall, dist_eq_norm]
      have : y₀ - (y₀ + u y₀) = -u y₀ := by abel
      rw [this, norm_neg]
      norm_num
      linarith
    obtain ⟨y, hy, hyy⟩ := hS hmem
    exact ⟨y, hy, hyy⟩

end DifferentialGeometry.Analysis.Calculus
