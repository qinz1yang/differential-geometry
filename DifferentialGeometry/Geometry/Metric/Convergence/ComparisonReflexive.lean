module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BoundedGeometry
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Convergence


open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def metricComparisonOnSelf (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (U : Set M) (times : Set ℝ) (order : ℕ) {eps : ℝ} (heps : 0 < eps) :
    Neck.MetricComparisonOn g g (id : M → M) U times order eps where
  pullback s := metricTensorField (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g s)
  pullback_eq := by
    intro s y hy v
    rw [metricTensorField_apply, mfderiv_id]
    rfl
  jet _ _ := 0
  jet_zero := by
    intro s y v
    simp [metricTensorField_apply, sub_self]
  jet_succ := by
    intro b s hs y hy v
    simp
  equivalence := by
    intro s hs y hy v
    have hnn := Compactness.CheegerGromov.Pointed.Bounds.HasCurvDerivBound.inner_self_nonneg (g s) y v
    simp only [metricTensorField_apply]
    constructor <;> nlinarith
  close := by
    intro a b hab s hs y hy
    have hz : tensor02CovDerivNormWith (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) a 0 (g s) (g s) y = 0 := by
      rw [tensor02CovDerivNormWith, Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
        Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, TensorInner.FiberMetric.normSq0S, TensorInner.FiberMetric.inner0S,
        MetricFiberData.inner, map_zero, Real.sqrt_zero]
    exact hz.le.trans heps.le

def metricComparisonOnRefl (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (U : Set M) (times : Set ℝ) (order : ℕ) {eps : ℝ} (heps : 0 < eps) :
    Neck.MetricComparisonOn g g (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) M : M → M) U times order eps := by
  have hid : (↑(DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) M) : M → M) = id := by
    funext x
    rfl
  rw [hid]
  exact metricComparisonOnSelf g U times order heps

end DifferentialGeometry.Geometry.Metric.Convergence
