module

public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm


open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M ↦ TensorField.TensorRSSpace r s I b)]
    (b : M) : NormedAddCommGroup (TensorField.TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

omit [CompleteSpace E] in
theorem inner_self_eq_tensorInnerPointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (T : TensorRSSpace r s I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    (inner ℝ T T : ℝ) =
      PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s x
        (TensorRSSpace.toModel T) (TensorRSSpace.toModel T) := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have hclm : (tensorRSRiemannianInnerCLM (I := I) (M := M) g r s x T T : ℝ) =
      PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s x
        (TensorRSSpace.toModel T) (TensorRSSpace.toModel T) :=
    tensorRSRiemannianInnerCLM_apply (I := I) (M := M) g r s x T T
  rw [← hclm]
  rfl

attribute [-instance] TensorField.tensorRSSpaceNormedAddCommGroup
  TensorField.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] in
theorem norm_eq_sqrt_tensorInnerPointwise
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (T : TensorRSSpace r s I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ‖T‖ =
      Real.sqrt
        (PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s x
          (TensorRSSpace.toModel T) (TensorRSSpace.toModel T)) := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  rw [← inner_self_eq_tensorInnerPointwise (I := I) (M := M) g r s x T]
  rw [real_inner_self_eq_norm_sq]
  exact (Real.sqrt_sq (norm_nonneg T)).symm

attribute [-instance] TensorField.tensorRSSpaceNormedAddCommGroup
  TensorField.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] in
theorem norm_eq_of_tensorInnerPointwise_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T S : TensorRSSpace r s I x)
    (h : PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s x
        (TensorRSSpace.toModel T) (TensorRSSpace.toModel T) =
      PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s x
        (TensorRSSpace.toModel S) (TensorRSSpace.toModel S)) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ‖T‖ = ‖S‖ := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  rw [norm_eq_sqrt_tensorInnerPointwise (I := I) (M := M) g r s x T,
    norm_eq_sqrt_tensorInnerPointwise (I := I) (M := M) g r s x S, h]


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm

end
