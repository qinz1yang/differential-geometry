module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
public import DifferentialGeometry.Geometry.TensorField.Defs

public section

section

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [MeasurableSpace M]

omit [MeasurableSpace M] in
private theorem time_spatial_derivative_add
    (w : ℝ × M → ℝ)
    (A : ∀ z : ℝ × M, (TangentSpace I z.2 →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    {f h : ℝ × M → ℝ} {t : ℝ} {x : M}
    (hft : DifferentiableAt ℝ (fun s => f (s, x)) t)
    (hht : DifferentiableAt ℝ (fun s => h (s, x)) t)
    (hfx : MDifferentiableAt I 𝓘(ℝ) (fun y => f (t, y)) x)
    (hhx : MDifferentiableAt I 𝓘(ℝ) (fun y => h (t, y)) x) :
    w (t, x) * deriv (fun s => f (s, x) + h (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y) + h (t, y)) x) =
    (w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x)) +
    (w (t, x) * deriv (fun s => h (s, x)) t +
      A (t, x) (mvfderiv I (fun y => h (t, y)) x)) := by
  rw [deriv_fun_add hft hht, mvfderiv_fun_add hfx hhx, map_add]
  ring

omit [MeasurableSpace M] in
private theorem mvfderiv_const_mul_field (c : ℝ) (f : M → ℝ) (x : M) :
    mvfderiv I (fun y => c * f y) x = c • mvfderiv I f x := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul, mvfderiv_const, zero_smul]
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · simpa only [smul_eq_mul, mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] using
      mvfderiv_fun_smul (mdifferentiableAt_const (c := c)) hf
  · have hcf : ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => c * f y) x := by
      intro hcf
      have hback := hcf.const_smul c⁻¹
      apply hf
      have hfun : c⁻¹ • (fun y => c * f y) = f := by
        funext y
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [hfun] at hback
      exact hback
    have hfzero : mvfderiv I f x = 0 := by
      simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
        ContinuousLinearMap.comp_zero]
    have hcfzero : mvfderiv I (fun y => c * f y) x = 0 := by
      simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hcf,
        ContinuousLinearMap.comp_zero]
    rw [hcfzero, hfzero, smul_zero]

omit [MeasurableSpace M] in
private theorem time_spatial_derivative_const_mul
    (w : ℝ × M → ℝ)
    (A : ∀ z : ℝ × M, (TangentSpace I z.2 →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (c : ℝ) (f : ℝ × M → ℝ) (t : ℝ) (x : M) :
    w (t, x) * deriv (fun s => c * f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => c * f (t, y)) x) =
    c * (w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x)) := by
  rw [deriv_const_mul_field, mvfderiv_const_mul_field, map_smul, smul_eq_mul]
  ring

theorem integrable_and_integral_integral_time_spatial_derivative_add
    (μ : Measure ℝ) (ν : ℝ → Measure M)
    (w : ℝ × M → ℝ)
    (A : ∀ z : ℝ × M, (TangentSpace I z.2 →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    {f h : ℝ × M → ℝ}
    (hft : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, DifferentiableAt ℝ (fun s => f (s, x)) t)
    (hht : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, DifferentiableAt ℝ (fun s => h (s, x)) t)
    (hfx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, MDifferentiableAt I 𝓘(ℝ) (fun y => f (t, y)) x)
    (hhx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, MDifferentiableAt I 𝓘(ℝ) (fun y => h (t, y)) x)
    (hfint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x)) (ν t))
    (hhint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) * deriv (fun s => h (s, x)) t +
      A (t, x) (mvfderiv I (fun y => h (t, y)) x)) (ν t))
    (hftime : Integrable (fun t => ∫ x, w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x) ∂ν t) μ)
    (hhtime : Integrable (fun t => ∫ x, w (t, x) * deriv (fun s => h (s, x)) t +
      A (t, x) (mvfderiv I (fun y => h (t, y)) x) ∂ν t) μ) :
    let R := fun (u : ℝ × M → ℝ) (t : ℝ) (x : M) =>
      w (t, x) * deriv (fun s => u (s, x)) t +
        A (t, x) (mvfderiv I (fun y => u (t, y)) x)
    (∀ᵐ t ∂μ, Integrable (R (f + h) t) (ν t)) ∧
      Integrable (fun t => ∫ x, R (f + h) t x ∂ν t) μ ∧
      (∫ t, ∫ x, R (f + h) t x ∂ν t ∂μ) =
        (∫ t, ∫ x, R f t x ∂ν t ∂μ) + ∫ t, ∫ x, R h t x ∂ν t ∂μ := by
  dsimp only
  have heq : ∀ᵐ t ∂μ, (fun x => w (t, x) * deriv (fun s => (f + h) (s, x)) t +
      A (t, x) (mvfderiv I (fun y => (f + h) (t, y)) x)) =ᵐ[ν t]
    (fun x => (w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x)) +
      (w (t, x) * deriv (fun s => h (s, x)) t +
      A (t, x) (mvfderiv I (fun y => h (t, y)) x))) := by
    filter_upwards [hft, hht, hfx, hhx] with t hftt hhtt hfxt hhxt
    filter_upwards [hftt, hhtt, hfxt, hhxt] with x hftx hhtx hfxx hhxx
    exact time_spatial_derivative_add w A hftx hhtx hfxx hhxx
  have hint : ∀ᵐ t ∂μ,
      (∫ x, w (t, x) * deriv (fun s => (f + h) (s, x)) t +
        A (t, x) (mvfderiv I (fun y => (f + h) (t, y)) x) ∂ν t) =
      (∫ x, w (t, x) * deriv (fun s => f (s, x)) t +
        A (t, x) (mvfderiv I (fun y => f (t, y)) x) ∂ν t) +
      ∫ x, w (t, x) * deriv (fun s => h (s, x)) t +
        A (t, x) (mvfderiv I (fun y => h (t, y)) x) ∂ν t := by
    filter_upwards [heq, hfint, hhint] with t ht hfi hhi
    rw [integral_congr_ae ht, integral_add hfi hhi]
  refine ⟨?_, (hftime.add hhtime).congr (Filter.EventuallyEq.symm hint), ?_⟩
  · filter_upwards [heq, hfint, hhint] with t ht hfi hhi
    exact (hfi.add hhi).congr ht.symm
  · rw [integral_congr_ae hint, integral_add hftime hhtime]

theorem integrable_and_integral_integral_time_spatial_derivative_const_mul
    (μ : Measure ℝ) (ν : ℝ → Measure M)
    (w : ℝ × M → ℝ)
    (A : ∀ z : ℝ × M, (TangentSpace I z.2 →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (c : ℝ) {f : ℝ × M → ℝ}
    (hfint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x)) (ν t))
    (hftime : Integrable (fun t => ∫ x, w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x) ∂ν t) μ) :
    let R := fun (u : ℝ × M → ℝ) (t : ℝ) (x : M) =>
      w (t, x) * deriv (fun s => u (s, x)) t +
        A (t, x) (mvfderiv I (fun y => u (t, y)) x)
    (∀ᵐ t ∂μ, Integrable (R (c • f) t) (ν t)) ∧
      Integrable (fun t => ∫ x, R (c • f) t x ∂ν t) μ ∧
      (∫ t, ∫ x, R (c • f) t x ∂ν t ∂μ) =
        c * ∫ t, ∫ x, R f t x ∂ν t ∂μ := by
  dsimp only
  have heq : ∀ᵐ t ∂μ, (fun x => w (t, x) * deriv (fun s => (c • f) (s, x)) t +
      A (t, x) (mvfderiv I (fun y => (c • f) (t, y)) x)) =ᵐ[ν t]
    (fun x => c * (w (t, x) * deriv (fun s => f (s, x)) t +
      A (t, x) (mvfderiv I (fun y => f (t, y)) x))) := by
    exact ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      time_spatial_derivative_const_mul w A c f t x
  have hint : ∀ᵐ t ∂μ,
      (∫ x, w (t, x) * deriv (fun s => (c • f) (s, x)) t +
        A (t, x) (mvfderiv I (fun y => (c • f) (t, y)) x) ∂ν t) =
      c * ∫ x, w (t, x) * deriv (fun s => f (s, x)) t +
        A (t, x) (mvfderiv I (fun y => f (t, y)) x) ∂ν t := by
    filter_upwards [heq] with t ht
    rw [integral_congr_ae ht, integral_const_mul]
  refine ⟨?_, (hftime.const_mul c).congr (Filter.EventuallyEq.symm hint), ?_⟩
  · filter_upwards [heq, hfint] with t ht hfi
    exact (hfi.const_mul c).congr ht.symm
  · rw [integral_congr_ae hint, integral_const_mul]

end DifferentialGeometry.Analysis.Parabolic

end

end

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic.WeakEquation

open MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem parabolic_test_residual_eq_covector
    (g : SmoothRiemannianMetric I M) (t : ℝ) (x : M)
    (w : ℝ) (X : TangentSpace I x) (ψ : ℝ × M → ℝ) :
    w * (deriv (fun s => ψ (s, x)) t +
      g.inner x X (DifferentialGeometry.Geometry.Operator.gradientFun g (fun y => ψ (t, y)) x)) =
      w * deriv (fun s => ψ (s, x)) t +
        (w • ContinuousLinearMap.apply ℝ ℝ X).toLinearMap
          (mvfderiv I (fun y => ψ (t, y)) x) := by
  rw [g.symm x X (DifferentialGeometry.Geometry.Operator.gradientFun g (fun y => ψ (t, y)) x), DifferentialGeometry.Geometry.Operator.inner_gradientFun]
  simp only [ContinuousLinearMap.coe_coe, smul_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem differentiableAt_time_slice_of_contMDiff
    {ψ : ℝ × M → ℝ}
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (t : ℝ) (x : M) :
    DifferentiableAt ℝ (fun s => ψ (s, x)) t := by
  have ht : ContDiff ℝ 1 (fun s : ℝ => ψ (s, x)) :=
    contMDiff_iff_contDiff.mp (hψ.comp (contMDiff_id.prodMk contMDiff_const))
  exact (ht.differentiable one_ne_zero).differentiableAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mdifferentiableAt_spatial_slice_of_contMDiff
    {ψ : ℝ × M → ℝ}
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (t : ℝ) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => ψ (t, y)) x :=
  (hψ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt one_ne_zero

variable [MeasurableSpace M]

theorem integrable_and_integral_integral_parabolic_test_residual_add
    (μ : Measure ℝ) (ν : ℝ → Measure M)
    (g : ℝ → SmoothRiemannianMetric I M) (w : ℝ × M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {ψ χ : ℝ × M → ℝ}
    (hψt : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, DifferentiableAt ℝ (fun s => ψ (s, x)) t)
    (hχt : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, DifferentiableAt ℝ (fun s => χ (s, x)) t)
    (hψx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
      MDifferentiableAt I 𝓘(ℝ) (fun y => ψ (t, y)) x)
    (hχx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
      MDifferentiableAt I 𝓘(ℝ) (fun y => χ (t, y)) x)
    (hψint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => ψ (t, y)) x))) (ν t))
    (hχint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) *
      (deriv (fun s => χ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => χ (t, y)) x))) (ν t))
    (hψtime : Integrable (fun t => ∫ x, w (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => ψ (t, y)) x)) ∂ν t) μ)
    (hχtime : Integrable (fun t => ∫ x, w (t, x) *
      (deriv (fun s => χ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => χ (t, y)) x)) ∂ν t) μ) :
    let R := fun (u : ℝ × M → ℝ) (t : ℝ) (x : M) => w (t, x) *
      (deriv (fun s => u (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => u (t, y)) x))
    (∀ᵐ t ∂μ, Integrable (R (ψ + χ) t) (ν t)) ∧
      Integrable (fun t => ∫ x, R (ψ + χ) t x ∂ν t) μ ∧
      (∫ t, ∫ x, R (ψ + χ) t x ∂ν t ∂μ) =
        (∫ t, ∫ x, R ψ t x ∂ν t ∂μ) + ∫ t, ∫ x, R χ t x ∂ν t ∂μ := by
  let A := fun z : ℝ × M =>
    (w z • ContinuousLinearMap.apply ℝ ℝ (X z.1 z.2)).toLinearMap
  have hR (u : ℝ × M → ℝ) (t : ℝ) (x : M) :
      w (t, x) * (deriv (fun s => u (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => u (t, y)) x)) =
      w (t, x) * deriv (fun s => u (s, x)) t +
        A (t, x) (mvfderiv I (fun y => u (t, y)) x) :=
    parabolic_test_residual_eq_covector (g t) t x (w (t, x)) (X t x) u
  have h := Analysis.Parabolic.integrable_and_integral_integral_time_spatial_derivative_add
    μ ν w A (f := ψ) (h := χ) hψt hχt hψx hχx
    (by simpa only [← hR] using hψint)
    (by simpa only [← hR] using hχint)
    (by simpa only [← hR] using hψtime)
    (by simpa only [← hR] using hχtime)
  simpa only [← hR] using h

theorem integrable_and_integral_integral_parabolic_test_residual_add_of_contMDiff
    (μ : Measure ℝ) (ν : ℝ → Measure M)
    (g : ℝ → SmoothRiemannianMetric I M) (w : ℝ × M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    {ψ χ : ℝ × M → ℝ}
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hχ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 χ)
    (hψint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => ψ (t, y)) x))) (ν t))
    (hχint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) *
      (deriv (fun s => χ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => χ (t, y)) x))) (ν t))
    (hψtime : Integrable (fun t => ∫ x, w (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => ψ (t, y)) x)) ∂ν t) μ)
    (hχtime : Integrable (fun t => ∫ x, w (t, x) *
      (deriv (fun s => χ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => χ (t, y)) x)) ∂ν t) μ) :
    let R := fun (u : ℝ × M → ℝ) (t : ℝ) (x : M) => w (t, x) *
      (deriv (fun s => u (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => u (t, y)) x))
    (∀ᵐ t ∂μ, Integrable (R (ψ + χ) t) (ν t)) ∧
      Integrable (fun t => ∫ x, R (ψ + χ) t x ∂ν t) μ ∧
      (∫ t, ∫ x, R (ψ + χ) t x ∂ν t ∂μ) =
        (∫ t, ∫ x, R ψ t x ∂ν t ∂μ) + ∫ t, ∫ x, R χ t x ∂ν t ∂μ := by
  exact integrable_and_integral_integral_parabolic_test_residual_add μ ν g w X
    (ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      differentiableAt_time_slice_of_contMDiff hψ t x)
    (ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      differentiableAt_time_slice_of_contMDiff hχ t x)
    (ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      mdifferentiableAt_spatial_slice_of_contMDiff hψ t x)
    (ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      mdifferentiableAt_spatial_slice_of_contMDiff hχ t x)
    hψint hχint hψtime hχtime

theorem integrable_and_integral_integral_parabolic_test_residual_const_mul
    (μ : Measure ℝ) (ν : ℝ → Measure M)
    (g : ℝ → SmoothRiemannianMetric I M) (w : ℝ × M → ℝ)
    (X : ℝ → (x : M) → TangentSpace I x)
    (c : ℝ) {ψ : ℝ × M → ℝ}
    (hψint : ∀ᵐ t ∂μ, Integrable (fun x => w (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => ψ (t, y)) x))) (ν t))
    (hψtime : Integrable (fun t => ∫ x, w (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => ψ (t, y)) x)) ∂ν t) μ) :
    let R := fun (u : ℝ × M → ℝ) (t : ℝ) (x : M) => w (t, x) *
      (deriv (fun s => u (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => u (t, y)) x))
    (∀ᵐ t ∂μ, Integrable (R (c • ψ) t) (ν t)) ∧
      Integrable (fun t => ∫ x, R (c • ψ) t x ∂ν t) μ ∧
      (∫ t, ∫ x, R (c • ψ) t x ∂ν t ∂μ) =
        c * ∫ t, ∫ x, R ψ t x ∂ν t ∂μ := by
  let A := fun z : ℝ × M =>
    (w z • ContinuousLinearMap.apply ℝ ℝ (X z.1 z.2)).toLinearMap
  have hR (u : ℝ × M → ℝ) (t : ℝ) (x : M) :
      w (t, x) * (deriv (fun s => u (s, x)) t +
        (g t).inner x (X t x) (DifferentialGeometry.Geometry.Operator.gradientFun (g t) (fun y => u (t, y)) x)) =
      w (t, x) * deriv (fun s => u (s, x)) t +
        A (t, x) (mvfderiv I (fun y => u (t, y)) x) :=
    parabolic_test_residual_eq_covector (g t) t x (w (t, x)) (X t x) u
  have h := Analysis.Parabolic.integrable_and_integral_integral_time_spatial_derivative_const_mul
    μ ν w A c (f := ψ)
    (by simpa only [← hR] using hψint)
    (by simpa only [← hR] using hψtime)
  simpa only [← hR] using h

end DifferentialGeometry.Analysis.Parabolic.WeakEquation
