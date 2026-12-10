module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.CovariantCompatibility
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.MetricLowering

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.Metric.PointwiseInner
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

def liftedTensorSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯) :
    Π y : M, Tensor0SSpace (r + s) I y :=
  fun y => Tensor0SSpace.ofModel
    (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g r s y (TensorRSSpace.toModel (S y)))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
@[simp]
lemma liftedTensorSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (y : M) :
    liftedTensorSection (I := I) (M := M) g r s S y =
      Tensor0SSpace.ofModel
        (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g r s y
          (TensorRSSpace.toModel (S y))) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
lemma toModel_liftedTensorSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (y : M) :
    Tensor0SSpace.toModel (liftedTensorSection (I := I) (M := M) g r s S y) =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g r s y
        (TensorRSSpace.toModel (S y)) := by
  rw [liftedTensorSection_apply, Tensor0SSpace.toModel_ofModel]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
lemma liftedTensorSection_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (r + s) ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel (r + s) ℝ E)
        (E := fun z : M => Tensor0SSpace (r + s) I z) y
        (liftedTensorSection (I := I) (M := M) g r s S y)) :=
  contMDiff_lifted_section (I := I) (M := M) g r s S

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
lemma liftedTensorSection_mdiffAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M) :
    TensorSectionMDiffAt (I := I) (r + s)
      (liftedTensorSection (I := I) (M := M) g r s S) x :=
  ((liftedTensorSection_contMDiff (I := I) (M := M) g r s S) x).mdifferentiableAt
    (by simp)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
lemma tensorInnerPointwise_eq_liftedTensorSection_inner
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (y : M) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s y
        (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y)) =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (r + s) g y
        (Tensor0SSpace.toModel (liftedTensorSection (I := I) (M := M) g r s W y))
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s S y)) := by
  rw [toModel_liftedTensorSection, toModel_liftedTensorSection]
  rfl

def loweredCovDerivAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M) (v : TangentSpace I x) :
    Tensor0SSpace (r + s) I x :=
  tensor0SCovariantDerivative I M (r + s) (leviCivitaConnection (I := I) g)
    (liftedTensorSection (I := I) (M := M) g r s S) x v

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] in
@[simp]
lemma loweredCovDerivAt_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M) (v : TangentSpace I x) :
    loweredCovDerivAt (I := I) (M := M) g r s S x v =
      tensor0SCovariantDerivative I M (r + s) (leviCivitaConnection (I := I) g)
        (liftedTensorSection (I := I) (M := M) g r s S) x v := rfl

open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S in
omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem tensorInnerPointwise_hasMFDerivAt_metricCompatible
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ)
        (fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s y
          (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y))) x v =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g r s W x v))
          (Tensor0SSpace.toModel
            (liftedTensorSection (I := I) (M := M) g r s S x))
        + DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (r + s) g x
          (Tensor0SSpace.toModel
            (liftedTensorSection (I := I) (M := M) g r s W x))
          (Tensor0SSpace.toModel
            (loweredCovDerivAt (I := I) (M := M) g r s S x v)) := by
  have hfun : (fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s y
        (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y))) =
      fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (r + s) g y
        (Tensor0SSpace.toModel (liftedTensorSection (I := I) (M := M) g r s W y))
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s S y)) := by
    funext y
    exact tensorInnerPointwise_eq_liftedTensorSection_inner
      (I := I) (M := M) g r s W S y
  rw [hfun]
  exact tensorInnerPointwise_0s_mfderiv_metricCompatible
    (I := I) (M := M) g (r + s)
    (liftedTensorSection (I := I) (M := M) g r s W)
    (liftedTensorSection (I := I) (M := M) g r s S)
    (liftedTensorSection_mdiffAt (I := I) (M := M) g r s W x)
    (liftedTensorSection_mdiffAt (I := I) (M := M) g r s S x) v

open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S in
omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem hasMFDerivAt_tensorInnerPointwise_metricCompatible
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W S : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (x : M) :
    HasMFDerivAt I 𝓘(ℝ, ℝ)
      (fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s y
        (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y))) x
      (tensorMetricCompatDiff (I := I) (M := M) g (r + s)
        (liftedTensorSection (I := I) (M := M) g r s W)
        (liftedTensorSection (I := I) (M := M) g r s S) x) := by
  have hfun : (fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g r s y
        (TensorRSSpace.toModel (W y)) (TensorRSSpace.toModel (S y))) =
      fun y : M => DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (r + s) g y
        (Tensor0SSpace.toModel (liftedTensorSection (I := I) (M := M) g r s W y))
        (Tensor0SSpace.toModel
          (liftedTensorSection (I := I) (M := M) g r s S y)) := by
    funext y
    exact tensorInnerPointwise_eq_liftedTensorSection_inner
      (I := I) (M := M) g r s W S y
  rw [hfun]
  exact tensorInnerPointwise_0s_hasMFDerivAt_metricCompatible
    (I := I) (M := M) g (r + s)
    (liftedTensorSection (I := I) (M := M) g r s W)
    (liftedTensorSection (I := I) (M := M) g r s S)
    (liftedTensorSection_mdiffAt (I := I) (M := M) g r s W x)
    (liftedTensorSection_mdiffAt (I := I) (M := M) g r s S x)

end Connection
end Geometry
end DifferentialGeometry

end
