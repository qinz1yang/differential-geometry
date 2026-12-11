module

public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.EvaluationBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM)
open DifferentialGeometry.Geometry.Metric (g0FlatCLM_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma coframeS_one_eq_g0FlatCLM
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (K : Fin 1 → Fin n) :
    coframeS (I := I) (M := M) g₀ x 1 e K = g0FlatCLM (I := I) g₀ x (e (K 0)) := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply, cotangentToDual_apply,
    cotangentToDual_apply]
  rw [show coframeS (I := I) (M := M) g₀ x 1 e K (fun _ : Fin 1 => w) =
      ∏ k : Fin 1, g₀.inner x (e (K k)) w from coframeS_apply (I := I) (M := M) g₀ x 1 e K _]
  rw [Fin.prod_univ_one]
  rw [g0FlatCLM_apply, dualToCotangent_apply]
  rfl

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x) (d a b c : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 1 3
    |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x from W)
          (g0FlatCLM (I := I) g₀ x d))
        (Fin.cons a (Fin.cons b ![c]))| ≤
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)‖ *
        Real.sqrt (g₀.inner x d d) *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 1 3
  have hbound := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.abs_tensorRS_eval_le_fiberNorm_mul
    (I := I) (M := M) g₀ x (r := 1) (s := 3) W
    (g0FlatCLM (I := I) g₀ x d) ![a, b, c]
  have hWnorm : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x W) =
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)‖ := by
    rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 1 3 x W]
    exact Real.sqrt_sq (norm_nonneg _)
  have hflat (v : TangentSpace I x) :
      g0FlatCLM (I := I) g₀ x v =
        dualToCotangent (I := I) (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g₀ x v) := by
    rw [g0FlatCLM_apply]
    rfl
  have hAnorm : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₀ x 1 (g0FlatCLM (I := I) g₀ x d)) =
      Real.sqrt (g₀.inner x d d) := by
    congr 1
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_one_eq_cotangent, hflat d,
      cotangentInner_dualToCotangent_tangentFlat]
  have hprod : (∏ j : Fin 3,
        Real.sqrt (g₀.inner x (![a, b, c] j) (![a, b, c] j))) =
      Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
        Real.sqrt (g₀.inner x c c) := by
    rw [Fin.prod_univ_three]
    rfl
  change |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (W (g0FlatCLM (I := I) g₀ x d)) ![a, b, c]| ≤
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)‖ *
        Real.sqrt (g₀.inner x d d) *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c)
  calc
    |DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (W (g0FlatCLM (I := I) g₀ x d)) ![a, b, c]| ≤
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x W) *
          Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₀ x 1 (g0FlatCLM (I := I) g₀ x d)) *
          ∏ j : Fin 3,
            Real.sqrt (g₀.inner x (![a, b, c] j) (![a, b, c] j)) := hbound
    _ = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)‖ *
          Real.sqrt (g₀.inner x d d) *
          (Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c)) := by
          rw [hWnorm, hAnorm, hprod]
    _ = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 3 I x)‖ *
          Real.sqrt (g₀.inner x d d) *
          Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) := by
          ring



end DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField

end
