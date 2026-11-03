module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
public import DifferentialGeometry.Analysis.Matrix.SqrtDeterminantScaling

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Matrix
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartDensity_eq_abs_det_mul_of_inner_eq
    (q h : SmoothRiemannianMetric I M) (α x : M)
    (hx : x ∈ (chartAt H α).source)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hL : ∀ v w, h.inner x v w = q.inner x (L v) (L w)) :
    chartDensity h α x = |LinearMap.det L| * chartDensity q α x := by
  classical
  let b := chartBasisFamily (I := I) α hx
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) := (q.inner x).toBilinForm
  let M := LinearMap.toMatrix b b L
  have hb (i : Fin (Module.finrank ℝ E)) :
      b i = chartBasisVecFiber (I := I) α i x :=
    chartBasisFamily_apply (I := I) α hx i
  have hq : chartGramMatrix q α x = LinearMap.BilinForm.toMatrix b B := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hb, hb]
    rfl
  have hh : chartGramMatrix h α x = M.transpose * chartGramMatrix q α x * M := by
    calc
      chartGramMatrix h α x = LinearMap.BilinForm.toMatrix b (B.comp L L) := by
        ext i j
        rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply, hb, hb]
        exact hL _ _
      _ = M.transpose * LinearMap.BilinForm.toMatrix b B * M := by
        rw [B.toMatrix_comp b b]
      _ = M.transpose * chartGramMatrix q α x * M := by rw [hq]
  have hdet := Matrix.sqrt_det_eq_abs_det_mul_sqrt_det_of_mul_transpose
    (Q := chartGramMatrix q α x) (H := chartGramMatrix h α x) (L := M) hh
  simpa only [chartDensity, M, LinearMap.det_toMatrix] using hdet

theorem riemannianVolumeDensity_eq_abs_det_of_inner_eq
    [T2Space M] [SigmaCompactSpace M]
    (q h : SmoothRiemannianMetric I M) (x : M)
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hL : ∀ v w, h.inner x v w = q.inner x (L v) (L w)) :
    riemannianVolumeDensity q h x = |LinearMap.det L| := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source q h x (mem_chart_source H x),
    chartDensity_eq_abs_det_mul_of_inner_eq q h x x (mem_chart_source H x) L hL]
  exact mul_div_cancel_right₀ _ (ne_of_gt (chartDensity_pos q x (mem_chart_source H x)))

end DifferentialGeometry.Integral.Measure
