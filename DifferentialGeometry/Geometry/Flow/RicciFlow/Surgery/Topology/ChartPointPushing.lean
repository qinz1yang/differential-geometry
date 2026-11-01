import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionFromObservedHistory
import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationTransport
import DifferentialGeometry.Topology.Manifold.IsotopyOrientation

noncomputable section

open Bundle Function Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

theorem preservesTangentOrientation_of_preservesManifoldOrientation
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N)
    (h : f.preservesOrientation oM.toManifoldOrientation oN.toManifoldOrientation) :
    PreservesTangentOrientation oM oN f := by
  refine ⟨f.contMDiff, fun x => ?_⟩
  have hbij : Function.Bijective (mfderiv ThreeModel ThreeModel (⇑f) x) := by
    have hcoe := Diffeomorph.mfderivToContinuousLinearEquiv_coe f
      (show (∞ : ℕ∞ω) ≠ 0 from by simp) (x := x)
    rw [← hcoe]
    exact (f.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨hbij, ?_⟩
  unfold PreservesTangentOrientationAt
  rw [← mfderivToContinuousLinearEquiv_toLinearEquiv_eq_ofBijective f x hbij]
  exact h x

end DifferentialGeometry.RicciFlow.Surgery.Topology
