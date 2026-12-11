module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Function.Jacobian
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs

public section

noncomputable section

open Bundle DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped Manifold ContDiff Matrix

namespace DifferentialGeometry.Analysis.Integration.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem paramGramMatrix_comp (g : SmoothRiemannianMetric I M)
    {Φ : E → M} {ψ : E → E} {x : E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    Parametric.paramGramMatrix g (Φ ∘ ψ) x =
      (LinearMap.toMatrix (chartModelBasis E) (chartModelBasis E) (fderiv ℝ ψ x).toLinearMap)ᵀ *
        Parametric.paramGramMatrix g Φ (ψ x) *
          LinearMap.toMatrix (chartModelBasis E) (chartModelBasis E) (fderiv ℝ ψ x).toLinearMap := by
  let D := mfderiv 𝓘(ℝ, E) I Φ (ψ x)
  let A := (fderiv ℝ ψ x).toLinearMap
  let B : LinearMap.BilinForm ℝ E := LinearMap.BilinForm.comp
    (g.inner (Φ (ψ x))).toLinearMap₁₂ D.toLinearMap D.toLinearMap
  have hchain : mfderiv 𝓘(ℝ, E) I (Φ ∘ ψ) x = D.comp (fderiv ℝ ψ x) := by
    rw [mfderiv_comp x hΦ hψ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have hleft : Parametric.paramGramMatrix g (Φ ∘ ψ) x = (B.comp A A).toMatrix (chartModelBasis E) := by
    ext i j
    simp only [Parametric.paramGramMatrix_apply, hchain, LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hbase : B.toMatrix (chartModelBasis E) = Parametric.paramGramMatrix g Φ (ψ x) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Parametric.paramGramMatrix_apply]
    rfl
  rw [hleft, LinearMap.BilinForm.toMatrix_comp (chartModelBasis E) (chartModelBasis E), hbase]

theorem paramDensity_comp (g : SmoothRiemannianMetric I M)
    {Φ : E → M} {ψ : E → E} {x : E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    Parametric.paramDensity g (Φ ∘ ψ) x = |(fderiv ℝ ψ x).det| * Parametric.paramDensity g Φ (ψ x) := by
  have hdet : (Parametric.paramGramMatrix g (Φ ∘ ψ) x).det =
      (fderiv ℝ ψ x).det ^ 2 * (Parametric.paramGramMatrix g Φ (ψ x)).det := by
    rw [paramGramMatrix_comp g hΦ hψ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      LinearMap.det_toMatrix]
    ring
  simp only [Parametric.paramDensity_apply, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem paramDensity_ratio_comp_continuousLinearEquiv (g : SmoothRiemannianMetric I M)
    {Φ : E → M} (L : E ≃L[ℝ] E) {x : E}
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ (L x))
    (hΦ₀ : MDifferentiableAt 𝓘(ℝ, E) I Φ 0) :
    Parametric.paramDensity g (Φ ∘ L) x / Parametric.paramDensity g (Φ ∘ L) 0 =
      Parametric.paramDensity g Φ (L x) / Parametric.paramDensity g Φ 0 := by
  have hzero : MDifferentiableAt 𝓘(ℝ, E) I Φ (L 0) := by simpa only [map_zero] using hΦ₀
  rw [paramDensity_comp g hΦ L.differentiableAt, paramDensity_comp g hzero L.differentiableAt]
  simp only [L.fderiv, map_zero]
  exact mul_div_mul_left _ _ (abs_ne_zero.mpr L.toLinearEquiv.isUnit_det'.ne_zero)

end DifferentialGeometry.Analysis.Integration.Measure
