module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold Topology
namespace DifferentialGeometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

theorem hasDerivWithinAt_scalar_comp_integralCurve {f : M → ℝ} {γ : ℝ → M}
    {V : (x : M) → TangentSpace I x} {s : Set ℝ} {t : ℝ}
    (hγ : IsMIntegralCurveOn γ V s) (ht : t ∈ s)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) :
    HasDerivWithinAt (f ∘ γ) ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (V (γ t))) s t := by
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (γ t)
  have hh := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  have hd : HasFDerivWithinAt (f ∘ γ)
      (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t)))) s t := hh.hasFDerivWithinAt
  have he : (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t)))) 1 = D (V (γ t)) := by
    change D ((1 : ℝ) • (show E from V (γ t))) = D (V (γ t))
    rw [one_smul]
  exact he ▸ hd.hasDerivWithinAt

theorem scalar_eq_affine_of_integralCurve_constant_rate {f : M → ℝ} {γ : ℝ → M}
    {V : (x : M) → TangentSpace I x} {s : Set ℝ} {a k : ℝ}
    (hγ : IsMIntegralCurveOn γ V s) (hs : Convex ℝ s) (ha : a ∈ s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t))
    (hrate : ∀ t ∈ s, (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (V (γ t)) = k) :
    EqOn (f ∘ γ) (fun t => f (γ a) + k * (t-a)) s := by
  let F : ℝ → ℝ := fun u => f (γ u) - k * u
  have hD : ∀ t ∈ s, HasDerivWithinAt F 0 s t := by
    intro t ht
    have hh := hasDerivWithinAt_scalar_comp_integralCurve hγ ht (hf t ht)
    rw [hrate t ht] at hh
    have hsub := hh.sub (((hasDerivAt_id t).const_mul k).hasDerivWithinAt (s := s))
    convert hsub using 1 <;> first | rfl | simp
  have hF : DifferentiableOn ℝ F s := fun t ht => (hD t ht).differentiableWithinAt
  have hF' : ∀ t ∈ s, fderivWithin ℝ F s t = 0 := by
    intro t ht
    by_cases h : UniqueDiffWithinAt ℝ s t
    · have hz := (hD t ht).hasFDerivWithinAt.fderivWithin h
      simpa [F] using hz
    · exact fderivWithin_zero_of_not_uniqueDiffWithinAt h
  intro t ht
  have hconst := hs.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hF hF' ha ht
  change f (γ t) = f (γ a) + k * (t - a)
  dsimp [F] at hconst
  linarith

end DifferentialGeometry.Manifold
