module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Geometry.HarmonicMap.ComplexGradientEquation
public import DifferentialGeometry.Analysis.Complex.BranchBounds

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem scalar_chart_complexGradient
    {U : ℂ → M} {p : M} {z : ℂ}
    (hX : ContDiffAt ℝ 1 (fun w => extChartAt 𝓘(ℝ, E) p (U w)) z)
    (ℓ : E →L[ℝ] ℝ) :
    let h : ℂ → ℝ := fun w => ℓ (extChartAt 𝓘(ℝ, E) p (U w))
    (⟨fderiv ℝ h z 1 / 2, -fderiv ℝ h z Complex.I / 2⟩ : ℂ) =
      ∑ i, (ℓ (Analysis.Multilinear.Coordinates.chartModelBasis E i) : ℂ) * chartComplexGradient p U i z := by
  classical
  let X : ℂ → E := fun w => extChartAt 𝓘(ℝ, E) p (U w)
  change ContDiffAt ℝ 1 X z at hX
  have hcoord (i : Fin (Module.finrank ℝ E)) (v : ℂ) :
      fderiv ℝ (fun w => chartCoordCLM E i (X w)) z v =
        chartCoordCLM E i (fderiv ℝ X z v) := by
    have hd := congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
      ((chartCoordCLM E i).hasFDerivAt.comp z
        (hX.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using hd
  have hscalar (v : ℂ) :
      fderiv ℝ (fun w => ℓ (X w)) z v = ℓ (fderiv ℝ X z v) := by
    have hd := congrArg (fun L : ℂ →L[ℝ] ℝ => L v)
      (ℓ.hasFDerivAt.comp z (hX.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using hd
  have hlin (v : E) :
      ℓ v = ∑ i, ℓ (Analysis.Multilinear.Coordinates.chartModelBasis E i) * chartCoordCLM E i v := by
    conv_lhs => rw [← (Analysis.Multilinear.Coordinates.chartModelBasis E).sum_equivFun v]
    simp only [map_sum, map_smul, smul_eq_mul, DifferentialGeometry.Geometry.Metric.Coordinates.chartCoordCLM_apply, mul_comm]
  have hgrad (i : Fin (Module.finrank ℝ E)) : chartComplexGradient p U i z =
      (⟨chartCoordCLM E i (fderiv ℝ X z 1) / 2,
        -chartCoordCLM E i (fderiv ℝ X z Complex.I) / 2⟩ : ℂ) := by
    change (⟨fderiv ℝ (fun w => chartCoordCLM E i (X w)) z 1 / 2,
      -fderiv ℝ (fun w => chartCoordCLM E i (X w)) z Complex.I / 2⟩ : ℂ) = _
    rw [hcoord, hcoord]
  change (⟨fderiv ℝ (fun w => ℓ (X w)) z 1 / 2,
    -fderiv ℝ (fun w => ℓ (X w)) z Complex.I / 2⟩ : ℂ) = _
  rw [hscalar, hscalar, hlin, hlin]
  apply Complex.ext
  · simp only [Complex.re_sum, hgrad, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · simp only [Complex.im_sum, hgrad, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem chartComplexGradient_normal_hessian_bound
    {U : ℂ → M} {a : ℂ} {p : M}
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 U a)
    (hsrc : U a ∈ (chartAt E p).source)
    {m : ℕ} {B : ℂ → (Fin (Module.finrank ℝ E) → ℂ)}
    (hB : ContDiffAt ℝ 1 B a)
    (hfactor : ∀ᶠ z in 𝓝 a,
      (fun i => chartComplexGradient p U i z) = (z - a) ^ m • B z)
    (ℓ : E →L[ℝ] ℝ)
    (hzero : ∑ i, (ℓ (Analysis.Multilinear.Coordinates.chartModelBasis E i) : ℂ) * B a i = 0) :
    let h : ℂ → ℝ := fun z => ℓ (extChartAt 𝓘(ℝ, E) p (U z))
    ∃ C > 0, ∀ᶠ z in 𝓝 a,
      DifferentiableAt ℝ (fderiv ℝ h) z ∧
      ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ C * ‖z - a‖ ^ m := by
  classical
  let h : ℂ → ℝ := fun z => ℓ (extChartAt 𝓘(ℝ, E) p (U z))
  let b : ℂ → ℂ := fun z => ∑ i, (ℓ (Analysis.Multilinear.Coordinates.chartModelBasis E i) : ℂ) * B z i
  have hb : ContDiffAt ℝ 1 b a := by
    dsimp only [b]
    exact ContDiffAt.sum fun i _ =>
      contDiffAt_const.mul (contDiffAt_pi.mp hB i)
  have hX : ContDiffAt ℝ 1 (fun z => extChartAt 𝓘(ℝ, E) p (U z)) a :=
    ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := 1) hsrc).comp a hU).contDiffAt
  have hfac : ∀ᶠ z in 𝓝 a,
      (⟨fderiv ℝ h z 1 / 2, -fderiv ℝ h z Complex.I / 2⟩ : ℂ) =
        (z - a) ^ m * b z := by
    filter_upwards [hX.eventually (by norm_num), hfactor] with z hz hzf
    rw [scalar_chart_complexGradient hz ℓ]
    have heval (i : Fin (Module.finrank ℝ E)) :
        chartComplexGradient p U i z = (z - a) ^ m * B z i := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hzf i
    simp only [b, heval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  exact DifferentialGeometry.Analysis.norm_fderiv_fderiv_le_of_wirtinger_factor
    hb hzero hfac

end DifferentialGeometry.Geometry
