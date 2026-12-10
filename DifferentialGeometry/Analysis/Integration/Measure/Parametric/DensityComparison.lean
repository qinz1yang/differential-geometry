module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
public import DifferentialGeometry.Analysis.Matrix.LoewnerDeterminant

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Integration.Measure.Parametric

open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem paramGramMatrix_eq_toMatrix (g : SmoothRiemannianMetric I M) (Ψ : E → M) (w : E) :
    paramGramMatrix g Ψ w = LinearMap.BilinForm.toMatrix (chartModelBasis E)
      ((g.inner (Ψ w)).toLinearMap₁₂.compl₁₂ (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap
        (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap) := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, paramGramMatrix_apply]
  rfl

theorem rpow_mul_sqrt_det_le_paramDensity (g : SmoothRiemannianMetric I M) (Ψ : E → M) (w : E)
    {B : LinearMap.BilinForm ℝ E} (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, 0 ≤ B x x)
    {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x : E, c * B x x ≤
      g.inner (Ψ w) (mfderiv 𝓘(ℝ, E) I Ψ w x) (mfderiv 𝓘(ℝ, E) I Ψ w x)) :
    c ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.sqrt (LinearMap.BilinForm.toMatrix (chartModelBasis E) B).det ≤
      paramDensity g Ψ w := by
  have hdet := LinearMap.BilinForm.det_toMatrix_le_det_toMatrix (chartModelBasis E)
    (B₁ := c • B) (B₂ := (g.inner (Ψ w)).toLinearMap₁₂.compl₁₂ (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap
        (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap)
    (fun x y => by
      simp only [LinearMap.smul_apply]
      rw [hsymm x y])
    (fun x y => g.symm (Ψ w) _ _)
    (fun x => mul_nonneg hc (hpos x)) hle
  have hdet_smul :
      (LinearMap.BilinForm.toMatrix (chartModelBasis E) (c • B)).det =
        c ^ Module.finrank ℝ E * (LinearMap.BilinForm.toMatrix (chartModelBasis E) B).det := by
    rw [LinearEquiv.map_smul, Matrix.det_smul, Fintype.card_fin]
  have hsqrt : Real.sqrt (c ^ Module.finrank ℝ E) =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc]
    ring_nf
  rw [hdet_smul, ← paramGramMatrix_eq_toMatrix] at hdet
  rw [paramDensity_apply, ← hsqrt, ← Real.sqrt_mul (pow_nonneg hc _)]
  exact Real.sqrt_le_sqrt hdet

theorem paramDensity_le_rpow_mul_sqrt_det (g : SmoothRiemannianMetric I M) (Ψ : E → M) (w : E)
    {B : LinearMap.BilinForm ℝ E} (hsymm : ∀ x y, B x y = B y x)
    {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x : E,
      g.inner (Ψ w) (mfderiv 𝓘(ℝ, E) I Ψ w x) (mfderiv 𝓘(ℝ, E) I Ψ w x) ≤ c * B x x) :
    paramDensity g Ψ w ≤ c ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.sqrt (LinearMap.BilinForm.toMatrix (chartModelBasis E) B).det := by
  have hdet := LinearMap.BilinForm.det_toMatrix_le_det_toMatrix (chartModelBasis E)
    (B₁ := (g.inner (Ψ w)).toLinearMap₁₂.compl₁₂ (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap
        (mfderiv 𝓘(ℝ, E) I Ψ w).toLinearMap) (B₂ := c • B)
    (fun x y => g.symm (Ψ w) _ _)
    (fun x y => by
      simp only [LinearMap.smul_apply]
      rw [hsymm x y])
    (fun x => metric_inner_self_nonneg g (Ψ w) _) hle
  have hdet_smul :
      (LinearMap.BilinForm.toMatrix (chartModelBasis E) (c • B)).det =
        c ^ Module.finrank ℝ E * (LinearMap.BilinForm.toMatrix (chartModelBasis E) B).det := by
    rw [LinearEquiv.map_smul, Matrix.det_smul, Fintype.card_fin]
  have hsqrt : Real.sqrt (c ^ Module.finrank ℝ E) =
      c ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc]
    ring_nf
  rw [hdet_smul, ← paramGramMatrix_eq_toMatrix] at hdet
  rw [paramDensity_apply, ← hsqrt, ← Real.sqrt_mul (pow_nonneg hc _)]
  exact Real.sqrt_le_sqrt hdet

end DifferentialGeometry.Analysis.Integration.Measure.Parametric
