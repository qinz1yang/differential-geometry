module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
theorem add_mul_le_comp_flow_of_mvfderiv {F : M → ℝ} {W : Set M} (hW : IsOpen W)
    (hF : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W) {Φ : ℝ → M → M} (hΦ0 : ∀ x, Φ 0 x = x)
    {V : (x : M) → TangentSpace I x}
    (hder : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x))))
    {κ : ℝ} (hκ : ∀ y ∈ W, κ ≤ mvfderiv I F y (V y)) :
    ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ W) → F x + κ * t ≤ F (Φ t x) := by
  intro x t ht hmem
  have hd : ∀ τ ∈ Icc 0 t, HasDerivAt (fun s => F (Φ s x)) (mvfderiv I F (Φ τ x) (V (Φ τ x))) τ := by
    intro τ hτ
    have hFd : MDifferentiableAt I 𝓘(ℝ, ℝ) F (Φ τ x) :=
      ((hF _ (hmem τ hτ)).contMDiffAt (hW.mem_nhds (hmem τ hτ))).mdifferentiableAt (by simp)
    have hfd : HasFDerivAt (fun s => F (Φ s x))
        ((mfderiv I 𝓘(ℝ, ℝ) F (Φ τ x)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ τ x)))) τ :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hFd.hasMFDerivAt.comp τ (hder τ x))
    apply hasDerivAt_iff_hasFDerivAt.mpr
    apply hfd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    change mfderiv I 𝓘(ℝ, ℝ) F (Φ τ x) (u • V (Φ τ x)) = u • mvfderiv I F (Φ τ x) (V (Φ τ x))
    rw [map_smul]
    rfl
  have hcont : ContinuousOn (fun s => F (Φ s x)) (Icc 0 t) := fun τ hτ =>
    (hd τ hτ).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun s => F (Φ s x)) (interior (Icc 0 t)) := fun τ hτ =>
    (hd τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
  have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 t) hcont hdiff
    (C := κ) (fun τ hτ => by
      rw [(hd τ (interior_subset hτ)).deriv]
      exact hκ _ (hmem τ (interior_subset hτ))) 0 ⟨le_rfl, ht⟩ t ⟨ht, le_rfl⟩ ht
  simp only [hΦ0, sub_zero] at h
  linarith

end DifferentialGeometry.Analysis
