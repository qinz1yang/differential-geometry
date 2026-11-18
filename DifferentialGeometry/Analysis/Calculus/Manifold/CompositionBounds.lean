module

public import DifferentialGeometry.Analysis.Calculus.CompositionBounds
public import DifferentialGeometry.Analysis.Calculus.Derivative.AffineComposition
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ep : Type*} [NormedAddCommGroup Ep] [NormedSpace ℝ Ep]

theorem manifold_comp_c1_var_scaled_le {G : F' → W} (hG : ContDiff ℝ 2 G) {A₁ A₂ : ℝ}
    (h1 : ∀ y, ‖fderiv ℝ G y‖ ≤ A₁) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ A₂)
    {f : M → W} {Vf : M → F'} {σ : M → ℝ} {x : M} {R : ℝ} (hR : R ≠ 0)
    (hf : f =ᶠ[𝓝 x] fun y => (R * σ y) • G (Vf y)) (hV : MDifferentiableAt I 𝓘(ℝ, F') Vf x)
    (hσ : MDifferentiableAt I 𝓘(ℝ, ℝ) σ x)
    (η : M → Ep) (U : Ep →L[ℝ] F') (u₀ : F') (ν : TangentSpace I x → ℝ) {ε L s₀ s₁ Gm : ℝ}
    (hval : ‖Vf x - (U (η x) + u₀)‖ ≤ ε)
    (hder : ∀ w, ‖mvfderiv I Vf x w - U (mvfderiv I η x w)‖ ≤ ε * ν w)
    (hbd : ∀ w, ‖U (mvfderiv I η x w)‖ ≤ L * ν w)
    (hσ0 : |σ x - 1| ≤ s₀) (hσ1 : ∀ w, |mvfderiv I σ x w| ≤ s₁ * ν w) (hGm : ‖G (Vf x)‖ ≤ Gm) :
    ‖R⁻¹ • f x - G (U (η x) + u₀)‖ ≤ s₀ * Gm + A₁ * ε ∧
      ∀ w, ‖R⁻¹ • mvfderiv I f x w -
        fderiv ℝ (fun a => G (U a + u₀)) (η x) (mvfderiv I η x w)‖ ≤
          (s₁ * Gm + s₀ * (A₁ * (L + ε)) + (A₁ + A₂ * L) * ε) * ν w := by
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (h1 0)
  have hs₀ : 0 ≤ s₀ := (abs_nonneg _).trans hσ0
  have hfx : f x = (R * σ x) • G (Vf x) := hf.eq_of_nhds
  have hGV : MDifferentiableAt I 𝓘(ℝ, W) (fun y => G (Vf y)) x :=
    (hGd (Vf x)).mdifferentiableAt.comp x hV
  have hRσ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => R * σ y) x :=
    (mdifferentiableAt_const (c := R)).mul hσ
  have hdGV : ∀ w, mvfderiv I (fun y => G (Vf y)) x w =
      fderiv ℝ G (Vf x) (mvfderiv I Vf x w) :=
    fun w => DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hV (hGd (Vf x)).hasFDerivAt w
  have hdRσ : ∀ w, mvfderiv I (fun y => R * σ y) x w = R * mvfderiv I σ x w := by
    intro w
    rw [show (fun y : M => R * σ y) = (fun y : M => (fun _ : M => R) y • σ y) by rfl,
      mvfderiv_fun_smul mdifferentiableAt_const hσ]
    simp [mvfderiv_const]
  have hdf : ∀ w, mvfderiv I f x w =
      (R * σ x) • fderiv ℝ G (Vf x) (mvfderiv I Vf x w) +
        (R * mvfderiv I σ x w) • G (Vf x) := by
    intro w
    rw [mvfderiv_congr hf w, mvfderiv_fun_smul hRσ hGV]
    rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdGV, hdRσ]
  have hc := fun w => norm_sub_and_fderiv_sub_le_of_c2 hG h1 h2 (Vf x) (U (η x) + u₀) (mvfderiv I Vf x w)
    (U (mvfderiv I η x w)) hval (hder w) (hbd w)
  refine ⟨?_, fun w => ?_⟩
  · rw [hfx, smul_smul, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]
    have he : σ x • G (Vf x) - G (U (η x) + u₀) =
        (σ x - 1) • G (Vf x) + (G (Vf x) - G (U (η x) + u₀)) := by
      rw [sub_smul, one_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hc 0).1)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hσ0 hGm (norm_nonneg _) hs₀
  · rw [hdf w, fderiv_affine_comp_apply hGd, smul_add, smul_smul, smul_smul, ← mul_assoc,
      ← mul_assoc, inv_mul_cancel₀ hR, one_mul, one_mul]
    set D₁ := fderiv ℝ G (Vf x) (mvfderiv I Vf x w) with hD₁
    set D₂ := fderiv ℝ G (U (η x) + u₀) (U (mvfderiv I η x w)) with hD₂
    have he : σ x • D₁ + mvfderiv I σ x w • G (Vf x) - D₂ =
        mvfderiv I σ x w • G (Vf x) + (σ x - 1) • D₁ + (D₁ - D₂) := by
      rw [sub_smul, one_smul]
      abel
    rw [he]
    have hD₁b : ‖D₁‖ ≤ A₁ * ((L + ε) * ν w) := by
      refine ((fderiv ℝ G (Vf x)).le_opNorm _).trans (mul_le_mul (h1 _) ?_ (norm_nonneg _) hA₁)
      have h3 := norm_sub_norm_le (mvfderiv I Vf x w) (U (mvfderiv I η x w))
      have h4 := hder w
      have h5 := hbd w
      nlinarith
    have hb1 : ‖mvfderiv I σ x w • G (Vf x)‖ ≤ s₁ * Gm * ν w := by
      rw [norm_smul, Real.norm_eq_abs]
      have hGm0 : 0 ≤ Gm := (norm_nonneg _).trans hGm
      calc |mvfderiv I σ x w| * ‖G (Vf x)‖ ≤ (s₁ * ν w) * Gm :=
            mul_le_mul (hσ1 w) hGm (norm_nonneg _) ((abs_nonneg _).trans (hσ1 w))
        _ = s₁ * Gm * ν w := by ring
    have hb2 : ‖(σ x - 1) • D₁‖ ≤ s₀ * (A₁ * (L + ε)) * ν w := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |σ x - 1| * ‖D₁‖ ≤ s₀ * (A₁ * ((L + ε) * ν w)) :=
            mul_le_mul hσ0 hD₁b (norm_nonneg _) hs₀
        _ = s₀ * (A₁ * (L + ε)) * ν w := by ring
    have hb3 := (hc w).2
    calc ‖mvfderiv I σ x w • G (Vf x) + (σ x - 1) • D₁ + (D₁ - D₂)‖ ≤
        ‖mvfderiv I σ x w • G (Vf x)‖ + ‖(σ x - 1) • D₁‖ + ‖D₁ - D₂‖ :=
          norm_add₃_le
      _ ≤ s₁ * Gm * ν w + s₀ * (A₁ * (L + ε)) * ν w + (A₁ + A₂ * L) * ε * ν w := by
          linarith
      _ = (s₁ * Gm + s₀ * (A₁ * (L + ε)) + (A₁ + A₂ * L) * ε) * ν w := by ring


theorem manifold_comp_c1_scaled_le {G : F' → W} (hG : ContDiff ℝ 2 G) {A₁ A₂ : ℝ}
    (h1 : ∀ y, ‖fderiv ℝ G y‖ ≤ A₁) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ A₂)
    {f : M → W} {Vf : M → F'} {x : M} {R : ℝ} (hR : R ≠ 0)
    (hf : f =ᶠ[𝓝 x] fun y => R • G (Vf y)) (hV : MDifferentiableAt I 𝓘(ℝ, F') Vf x)
    (η : M → Ep) (U : Ep →L[ℝ] F') (u₀ : F') (ν : TangentSpace I x → ℝ) {ε L : ℝ}
    (hval : ‖Vf x - (U (η x) + u₀)‖ ≤ ε)
    (hder : ∀ w, ‖mvfderiv I Vf x w - U (mvfderiv I η x w)‖ ≤ ε * ν w)
    (hbd : ∀ w, ‖U (mvfderiv I η x w)‖ ≤ L * ν w) :
    ‖R⁻¹ • f x - G (U (η x) + u₀)‖ ≤ A₁ * ε ∧
      ∀ w, ‖R⁻¹ • mvfderiv I f x w -
        fderiv ℝ (fun a => G (U a + u₀)) (η x) (mvfderiv I η x w)‖ ≤ (A₁ + A₂ * L) * ε * ν w := by
  have h := manifold_comp_c1_var_scaled_le (I := I) (G := G) hG h1 h2
    (f := f) (Vf := Vf) (σ := fun _ => 1) (x := x) (R := R) hR
    (by simpa using hf) hV (mdifferentiableAt_const (c := (1 : ℝ)))
    η U u₀ ν (s₀ := 0) (s₁ := 0) (Gm := ‖G (Vf x)‖)
    hval hder hbd (by norm_num) (fun w => by simp [mvfderiv_const]) (le_refl _)
  simpa using h


end DifferentialGeometry.Analysis
