module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.ConnectionDifference
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.PointwiseInner.DualMetric
public import DifferentialGeometry.Geometry.TensorField.OutputLowering

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

def connectionDifferenceOutAt (g : SmoothRiemannianMetric I M)
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _)) (x : M) :
    Tensor0SSpace 3 I x :=
  Tensor0SSpace.ofModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 1 2 x
      (TensorRSSpace.toModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x)))

omit [SigmaCompactSpace M] [T2Space M] in
private theorem connectionDifferenceOutAt_apply (g : SmoothRiemannianMetric I M)
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _)) (x : M)
    (w : Fin 3 -> TangentSpace I x) :
    connectionDifferenceOutAt (I := I) g cov cov' x w =
      g.inner x (w 0) (CovariantDerivative.difference cov cov' x (w 2) (w 1)) := by
  change
    DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 1 2 x
        (TensorRSSpace.toModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (TensorNabla.Tensor0S.connectionDifferenceTensorAt (I := I) cov cov' x))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (w i)) = _
  rw [DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices_apply]
  change
    Tensor0SSpace.eval
      (bilinearCovectorComp (I := I) (CovariantDerivative.difference cov cov' x)
        (Tensor0SSpace.ofModel (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (DifferentialGeometry.Geometry.Metric.PointwiseInner.separableFormAt (I := I) (M := M) g x 1
            (fun i : Fin 1 =>
              tangentSpaceModelContinuousLinearEquiv (I := I) x (w (Fin.castAdd 2 i))))))
        (fun j : Fin 2 => w (Fin.natAdd 1 j)) = _
  rw [bilinearCovectorComp_apply]
  change
    DifferentialGeometry.Geometry.Metric.PointwiseInner.separableFormAt (I := I) (M := M) g x 1
        (fun i : Fin 1 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x (w (Fin.castAdd 2 i)))
        (fun _ : Fin 1 =>
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (CovariantDerivative.difference cov cov' x
              (w (Fin.natAdd 1 (1 : Fin 2))) (w (Fin.natAdd 1 (0 : Fin 2))))) = _
  rw [DifferentialGeometry.Geometry.Metric.PointwiseInner.separableFormAt_apply]
  simp only [DifferentialGeometry.Geometry.Metric.PointwiseInner.modelInnerAt_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  simp

def connectionDifferenceLowAt (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 3 I x :=
  ContinuousMultilinearMap.domDomCongr lowerStdPerm
    (connectionDifferenceOutAt (I := I) g₁ (metricCov (I := I) g₁) (metricCov (I := I) g₂) x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionDifferenceLowAt_apply (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 3 -> TangentSpace I x) :
    Tensor0SSpace.eval (connectionDifferenceLowAt (I := I) g₁ g₂ x) v =
      g₁.inner x
        (CovariantDerivative.difference (metricCov (I := I) g₁) (metricCov (I := I) g₂) x
          (v 1) (v 0))
        (v 2) := by
  have h : Tensor0SSpace.eval (connectionDifferenceLowAt (I := I) g₁ g₂ x) v =
      g₁.inner x (v 2)
        (CovariantDerivative.difference (metricCov (I := I) g₁) (metricCov (I := I) g₂) x
          (v 1) (v 0)) :=
    connectionDifferenceOutAt_apply (I := I) g₁ (metricCov (I := I) g₁) (metricCov (I := I) g₂) x
      (fun i : Fin 3 => v (lowerStdPerm i))
  rw [h]
  exact g₁.symm x (v 2)
    (CovariantDerivative.difference (metricCov (I := I) g₁) (metricCov (I := I) g₂) x
      (v 1) (v 0))

omit [SigmaCompactSpace M] in
@[simp]
theorem connectionDifferenceLowAt_self (g : SmoothRiemannianMetric I M) (x : M) :
    connectionDifferenceLowAt (I := I) g g x = 0 := by
  refine ContinuousMultilinearMap.ext fun v => ?_
  change Tensor0SSpace.eval (connectionDifferenceLowAt (I := I) g g x) v =
    Tensor0SSpace.eval 0 v
  have hself : CovariantDerivative.difference (metricCov (I := I) g) (metricCov (I := I) g) x = 0 := by
    classical
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨σ, hσx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M -> Type _)) x w
    have hσ : MDiffAt (T% fun y => σ y) x := σ.mdifferentiableAt
    have h := IsCovariantDerivativeOn.difference_apply
      (metricCov (I := I) g).isCovariantDerivativeOnUniv
      (metricCov (I := I) g).isCovariantDerivativeOnUniv
      (x := x) (Set.mem_univ x) (σ := fun y => σ y) hσ
    rw [sub_self] at h
    rw [← hσx]
    simpa [CovariantDerivative.difference] using h
  rw [connectionDifferenceLowAt_apply, hself]
  change g.inner x 0 (v 2) = 0
  rw [map_zero (g.inner x), zero_apply]

omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionDifferenceLow_eq_lower (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    connectionDifferenceLowAt (I := I) g₁ g₂ x =
      lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x)
        (CovariantDerivative.difference (metricCov (I := I) g₁)
          (metricCov (I := I) g₂) x) := by
  refine tensor0SSpace_ext (𝕜 := Real) 3 x fun v => ?_
  change Tensor0SSpace.eval (connectionDifferenceLowAt (I := I) g₁ g₂ x) v =
    Tensor0SSpace.eval
      (lowerBilin (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x)
        (CovariantDerivative.difference (metricCov (I := I) g₁)
          (metricCov (I := I) g₂) x)) v
  rw [connectionDifferenceLowAt_apply, lowerBilin_apply, MetricCompatibility.Tensor.metricTensorField_eval]
  simp

def connectionDifferenceSq (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 3 (connectionDifferenceLowAt (I := I) g₁ g₂ x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem connectionDifferenceSq_def (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    connectionDifferenceSq (I := I) g₁ g₂ x =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 3 (connectionDifferenceLowAt (I := I) g₁ g₂ x) := rfl

end DifferentialGeometry.Geometry.Connection

end
