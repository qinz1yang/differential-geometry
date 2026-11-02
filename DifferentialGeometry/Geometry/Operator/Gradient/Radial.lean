import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula

set_option autoImplicit false

noncomputable section

open Bundle Set Filter
open scoped Manifold ContDiff BigOperators Topology

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private theorem radial_partial (z z₀ : E) (ρ : ℝ) (i : Fin (Module.finrank ℝ E)) :
    partialDeriv (E := E) i
      (fun w => ρ ^ 2 - ‖toEuclidean (E := E) (w - z₀)‖ ^ 2) z =
      -2 * (toEuclidean (E := E) (z - z₀)) i := by
  have h := (((toEuclidean (E := E)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const z₀))).norm_sq
  have h' := h.const_sub (ρ ^ 2)
  simp only [Function.comp_def, id_eq] at h'
  unfold partialDeriv
  rw [h'.fderiv]
  simp only [neg_apply,
    ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
    coe_innerSL_apply, chartModelBasis_apply,
    ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_single_right,
    starRingEnd_apply, star_trivial, one_mul]
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem gradient_norm_sq_eq_four_mul_chartInvGram_radial
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c x : M)
    (hx : x ∈ (chartAt H c).source) (rho : ℝ)
    (hfeq : f =ᶠ[𝓝 x] fun y =>
      rho ^ 2 - ‖toEuclidean (E := E) (extChartAt I c y - extChartAt I c c)‖ ^ 2) :
    g.inner x (gradientFun (I := I) g f x) (gradientFun (I := I) g f x) =
      4 * ∑ i, ∑ j,
        chartInvGramOnE (I := I) g c i j (extChartAt I c x) *
          (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) i *
          (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) j := by
  have hxext : x ∈ (extChartAt I c).source := by simpa only [extChartAt_source] using hx
  have hz := (extChartAt I c).map_source hxext
  have hW := isOpen_extChartAt_target (I := I) c
  have hsymm : Tendsto (extChartAt I c).symm (𝓝 (extChartAt I c x)) (𝓝 x) := by
    simpa only [(extChartAt I c).left_inv hxext] using
      ((continuousOn_extChartAt_symm (I := I) c).continuousAt (hW.mem_nhds hz)).tendsto
  have hchart : scalarOnE (I := I) c f =ᶠ[𝓝 (extChartAt I c x)]
      (fun y => rho ^ 2 - ‖toEuclidean (E := E) (y - extChartAt I c c)‖ ^ 2) := by
    filter_upwards [hfeq.comp_tendsto hsymm, hW.mem_nhds hz] with y hy hyW
    change f ((extChartAt I c).symm y) = _
    simp only [Function.comp_apply] at hy
    rw [hy, (extChartAt I c).right_inv hyW]
  have hpartial (i : Fin (Module.finrank ℝ E)) :
      partialDeriv (E := E) i (scalarOnE (I := I) c f) (extChartAt I c x) =
        -2 * (toEuclidean (E := E) (extChartAt I c x - extChartAt I c c)) i := by
    change fderiv ℝ (scalarOnE (I := I) c f) (extChartAt I c x) (chartModelBasis E i) = _
    rw [hchart.fderiv_eq]
    exact radial_partial (E := E) (extChartAt I c x) (extChartAt I c c) rho i
  change g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g f x) = _
  rw [grad_norm_sq_chart g c (hf.mdifferentiable (by simp) x) hx]
  simp_rw [hpartial]
  simp only [chartInvGramOnE_def, (extChartAt I c).left_inv hxext]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end DifferentialGeometry.Geometry.Operator
