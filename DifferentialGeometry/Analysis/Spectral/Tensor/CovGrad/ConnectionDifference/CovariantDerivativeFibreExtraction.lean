module

public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.EvaluationBound
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm

@[expose] public section

open DifferentialGeometry.TensorMetric (coframeS coframeS_apply
  exists_tangent_orthonormalBasis_with_norm_sum fiberNormSqComponent)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.TensorMetric

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

local instance CovariantDerivativeFibreExtraction.tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ Tensor0SBundle.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (Tensor0SBundle.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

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

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem abs_tensor_one_three_flat_eval_le_fibreNorm_mul_sqrt
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 1 3 I x) (d a b c : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => Tensor0SBundle.TensorRSSpace 1 3 I y) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 1 3
    |Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from W)
          (g0FlatCLM (I := I) g₀ x d))
        (Fin.cons a (Fin.cons b ![c]))| ≤
      ‖(W : Tensor0SBundle.TensorRSSpace 1 3 I x)‖ *
        Real.sqrt (g₀.inner x d d) *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => Tensor0SBundle.TensorRSSpace 1 3 I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 1 3
  have hbound := DifferentialGeometry.TensorMetric.abs_tensorRS_eval_le_fiberNorm_mul
    (I := I) (M := M) g₀ x (r := 1) (s := 3) W
    (g0FlatCLM (I := I) g₀ x d) ![a, b, c]
  have hWnorm : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x W) =
      ‖(W : Tensor0SBundle.TensorRSSpace 1 3 I x)‖ := by
    rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 1 3 x W]
    exact Real.sqrt_sq (norm_nonneg _)
  have hflat (v : TangentSpace I x) :
      g0FlatCLM (I := I) g₀ x v =
        dualToCotangent (I := I) (tangentFlatLinear (I := I) g₀ x v) := by
    rw [g0FlatCLM_apply]
    rfl
  have hAnorm : Real.sqrt (normSq0S (I := I) g₀ x 1 (g0FlatCLM (I := I) g₀ x d)) =
      Real.sqrt (g₀.inner x d d) := by
    congr 1
    rw [normSq0S, inner0S_one_eq_cotangent, hflat d,
      cotangentInner_dualToCotangent_tangentFlat]
  have hprod : (∏ j : Fin 3,
        Real.sqrt (g₀.inner x (![a, b, c] j) (![a, b, c] j))) =
      Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
        Real.sqrt (g₀.inner x c c) := by
    rw [Fin.prod_univ_three]
    rfl
  change |Tensor0SSpace.eval (W (g0FlatCLM (I := I) g₀ x d)) ![a, b, c]| ≤
      ‖(W : Tensor0SBundle.TensorRSSpace 1 3 I x)‖ *
        Real.sqrt (g₀.inner x d d) *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c)
  calc
    |Tensor0SSpace.eval (W (g0FlatCLM (I := I) g₀ x d)) ![a, b, c]| ≤
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g₀ 1 3 x W) *
          Real.sqrt (normSq0S (I := I) g₀ x 1 (g0FlatCLM (I := I) g₀ x d)) *
          ∏ j : Fin 3,
            Real.sqrt (g₀.inner x (![a, b, c] j) (![a, b, c] j)) := hbound
    _ = ‖(W : Tensor0SBundle.TensorRSSpace 1 3 I x)‖ *
          Real.sqrt (g₀.inner x d d) *
          (Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c)) := by
          rw [hWnorm, hAnorm, hprod]
    _ = ‖(W : Tensor0SBundle.TensorRSSpace 1 3 I x)‖ *
          Real.sqrt (g₀.inner x d d) *
          Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) := by
          ring

end Curvature
end Geometry
end DifferentialGeometry

end
