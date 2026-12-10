module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.SlotPermutation

public section


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

lemma inner_nat_cast
    (g : SmoothRiemannianMetric I M) (x : M) {a b : ℕ} (h : a = b)
    (A B : ContinuousMultilinearMap ℝ (fun _ : Fin b => E) ℝ) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) a g x
        (A.domDomCongr (finCongr h.symm))
        (B.domDomCongr (finCongr h.symm)) =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) b g x A B := by
  subst a
  simpa only [finCongr_refl] using
    (DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_0s_domDomCongr (I := I) (M := M) g x b
      (Equiv.refl (Fin b)) A B)

lemma lowerAllUpperIndices_toRS0_eq_domDomCongr_finCongr
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A : Tensor0SSpace s I x) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace A)) =
      (Tensor0SSpace.toModel A).domDomCongr
        (finCongr (Nat.zero_add s).symm) := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices_apply, separableFormAt_zero]
  have hunit_model : Tensor0SSpace.toModel
      (Tensor0SSpace.ofModel (I := I) (x := x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
    rw [Tensor0SSpace.toModel_ofModel]
  rw [← hunit_model]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x
    (Tensor0SSpace.toTensorRSSpace A)
    (Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)))]
  rw [Tensor0SSpace.toRS0_apply]
  have hone : Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      (Tensor0SSpace.ofModel (I := I) (x := x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))) = 1 := by
    rw [Tensor0SSpace.evalScalar_apply]
    change Tensor0SSpace.toModel
      (Tensor0SSpace.ofModel (I := I) (x := x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)))
        Fin.elim0 = 1
    rw [Tensor0SSpace.toModel_ofModel]
    rfl
  rw [hone, one_smul]
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext j
  congr 1
  exact (Fin.ext (by simp)).symm

lemma tensorInnerPointwise_toRS0_eq_covariantTensorInnerPointwise
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (A B : Tensor0SSpace s I x) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace A))
        (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace B)) =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) s g x
        (Tensor0SSpace.toModel A) (Tensor0SSpace.toModel B) := by
  rw [show DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 s x
      (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace A))
      (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace B)) =
        DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (0 + s) g x
          (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 0 s x
            (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace A)))
          (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 0 s x
            (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace B))) from rfl]
  rw [lowerAllUpperIndices_toRS0_eq_domDomCongr_finCongr (I := I) (M := M) g s x A,
    lowerAllUpperIndices_toRS0_eq_domDomCongr_finCongr (I := I) (M := M) g s x B]
  exact inner_nat_cast (I := I) (M := M) g x (Nat.zero_add s)
    (Tensor0SSpace.toModel A) (Tensor0SSpace.toModel B)

lemma inner_toRS0_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B : Tensor0SSpace 0 I x) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 0 x
        (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace A))
        (TensorRSSpace.toModel (Tensor0SSpace.toTensorRSSpace B)) =
      Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x A *
        Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x B := by
  rw [tensorInnerPointwise_toRS0_eq_covariantTensorInnerPointwise (I := I) (M := M) g 0 x,
    DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise_0s_zero_arity,
    Tensor0SSpace.evalScalar_apply, Tensor0SSpace.evalScalar_apply]
  rfl

lemma inner_toRS0_scalar
    (g : SmoothRiemannianMetric I M) (x : M) (a b : ℝ) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 0 x
        (TensorRSSpace.toModel
          (Tensor0SSpace.toTensorRSSpace ((Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm a)))
        (TensorRSSpace.toModel
          (Tensor0SSpace.toTensorRSSpace ((Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm b))) =
      a * b := by
  rw [inner_toRS0_zero (I := I) (M := M) g x]
  change Connection.Realization.Tensor0SBridge.tensor0Iso I M x ((Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm a) *
    Connection.Realization.Tensor0SBridge.tensor0Iso I M x ((Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm b) = a * b
  rw [ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

end Connection
end Geometry
end DifferentialGeometry

end
