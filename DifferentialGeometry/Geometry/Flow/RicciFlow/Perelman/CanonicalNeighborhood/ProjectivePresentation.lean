import Mathlib.Topology.Homeomorph.Quotient
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.FreeOrthogonalAction
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
import DifferentialGeometry.Geometry.TensorField.Alternating.Bundle.Defs
import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Descent
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen
import DifferentialGeometry.Topology.ProjectiveSpace.Manifold
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace ThreeSpace Z]
  [IsManifold ThreeSpaceModel ∞ Z]

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

theorem ProjectivePresentation.isLocalDiffeomorph (pr : ProjectivePresentation Z) :
    IsLocalDiffeomorph (𝓡 3) ThreeSpaceModel ∞ pr.quotient := by
  intro x
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ x) pr.smooth.contMDiffOn
  exact ⟨(LinearEquiv.ofBijective (mfderiv (𝓡 3) ThreeSpaceModel pr.quotient x).toLinearMap
    (pr.local_diffeo x)).toContinuousLinearEquiv, rfl⟩

theorem ProjectivePresentation.exists_realProjectiveThree_diffeomorph
    (pr : ProjectivePresentation Z) :
    ∃ e : RealProjectiveThreeSpace ≃ₘ⟮ThreeSpaceModel, ThreeSpaceModel⟯ Z,
      ∀ a : Sphere 3, e (realProjectiveSpaceQuotientMap a) = pr.quotient a := by
  let f : C(Sphere 3, Z) := ⟨pr.quotient, pr.smooth.continuous⟩
  let q : C(Sphere 3, RealProjectiveThreeSpace) :=
    ⟨realProjectiveSpaceQuotientMap,
      (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (n := 3)).contMDiff.continuous⟩
  have hq : IsQuotientMap q := (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (n := 3)).isOpenMap.isQuotientMap
    q.continuous realProjectiveSpaceQuotientMap_surjective
  have hf : IsQuotientMap f := pr.isLocalDiffeomorph.isOpenMap.isQuotientMap f.continuous pr.onto
  have hker (x y : Sphere 3) : Setoid.ker q x y ↔ Setoid.ker f x y :=
    (realProjectiveSpaceQuotientMap_eq_iff (x := x) (y := y)).trans (pr.fibers x y).symm
  let e : Quotient (Setoid.ker q) ≃ₜ Quotient (Setoid.ker f) :=
    Homeomorph.Quotient.congrRight hker
  let d := (hq.homeomorph.symm.trans e).trans hf.homeomorph
  have hd (a : Sphere 3) : d (realProjectiveSpaceQuotientMap a) = pr.quotient a := by
    have ha : hq.homeomorph (Quotient.mk (Setoid.ker q) a) = q a := rfl
    change hf.homeomorph (e (hq.homeomorph.symm (q a))) = f a
    rw [← ha, hq.homeomorph.symm_apply_apply]
    rfl
  obtain ⟨D, hD⟩ := KappaSolutions.exists_diffeomorph_of_homeomorph_comp_localDiffeomorph
    q (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (n := 3)) realProjectiveSpaceQuotientMap_surjective
    f pr.isLocalDiffeomorph d hd
  exact ⟨D, fun a => (congrFun hD (realProjectiveSpaceQuotientMap a)).trans (hd a)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
