module

public import DifferentialGeometry.Topology.ThreeManifold.CutCapFrontierCanonicalReduction
public import DifferentialGeometry.Topology.ThreeManifold.CutCapLocalReconstructionReduction
public import DifferentialGeometry.Topology.ThreeManifold.CutCapSummandCountInvariance
public import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutComponentRealization
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

def finiteConnectedSumSummandCountUniqueRaw
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) : Prop :=
  ∀ (K K' : List (ConnectedClosedOrientedManifold.{u} 3)),
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold
      (finiteConnectedSum (L ++ K')).toClosedOrientedManifold) →
    K.length = K'.length

theorem not_finiteConnectedSumSummandCountUniqueRaw_nil :
    ¬ finiteConnectedSumSummandCountUniqueRaw
      ([] : List (ConnectedClosedOrientedManifold.{u} 3)) := by
  intro h
  have hlen := h [] [standardThreeSphereLift.{u}]
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
  simp at hlen

theorem not_forall_finiteConnectedSumSummandCountUniqueRaw :
    ¬ (∀ L : List (ConnectedClosedOrientedManifold.{u} 3),
        finiteConnectedSumSummandCountUniqueRaw L) :=
  fun h => not_finiteConnectedSumSummandCountUniqueRaw_nil (h _)

theorem exists_isSphereTwoTimesCircleFactor_zero :
    ∃ S : ConnectedClosedOrientedManifold.{0} 3, isSphereTwoTimesCircleFactor S :=
  ⟨sphereTwoTimesCircleLift, isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift⟩

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3}

def cutCapSummandFrontier (E : SphericalCutCapTransition M Q) : Prop :=
  E.NoTubeRealization ∧ E.cutComponentGluing ∧ E.cutCapSummandCountDetermined

theorem cutCapSummandFrontier_of_noTube_of_gluing_of_count
    (E : SphericalCutCapTransition M Q) (hnoTube : E.NoTubeRealization)
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.cutCapSummandFrontier :=
  ⟨hnoTube, hglue, hcount⟩

theorem noTubeRealization_of_cutCapSummandFrontier (E : SphericalCutCapTransition M Q)
    (h : E.cutCapSummandFrontier) : E.NoTubeRealization :=
  h.1

theorem cutComponentGluing_of_cutCapSummandFrontier (E : SphericalCutCapTransition M Q)
    (h : E.cutCapSummandFrontier) : E.cutComponentGluing :=
  h.2.1

theorem cutCapSummandCountDetermined_of_cutCapSummandFrontier
    (E : SphericalCutCapTransition M Q) (h : E.cutCapSummandFrontier) :
    E.cutCapSummandCountDetermined :=
  h.2.2

theorem componentConnectedSumDecomposition_of_cutCapSummandFrontier
    (E : SphericalCutCapTransition M Q) (h : E.cutCapSummandFrontier) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_iff_noTubeRealization_and_cutComponentRealization.mpr
    ⟨h.1, E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
      h.2.1 h.2.2⟩

theorem hsum_of_event_data (E : SphericalCutCapTransition M Q)
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hnoTube : E.NoTubeRealization) (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDetermined) : E.sphericalGraphSumRealization S :=
  E.sphericalGraphSumRealization_of_componentConnectedSumDecomposition S hS
    (E.componentConnectedSumDecomposition_of_cutCapSummandFrontier
      (E.cutCapSummandFrontier_of_noTube_of_gluing_of_count hnoTube hglue hcount))

theorem sphericalGraphSumRealization_of_cutCapSummandFrontier
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (hS : isSphereTwoTimesCircleFactor S) (h : E.cutCapSummandFrontier) :
    E.sphericalGraphSumRealization S :=
  E.hsum_of_event_data S hS h.1 h.2.1 h.2.2

theorem hsum_of_event_data_of_uncutCappingRealization
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (hS : isSphereTwoTimesCircleFactor S) (hcap : E.UncutCappingRealization)
    (hpres : E.CappedPresentationRealization) (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDetermined) : E.sphericalGraphSumRealization S :=
  E.hsum_of_event_data S hS
    (E.noTubeRealization_of_uncutCappingRealization_of_cappedPresentationRealization hcap hpres)
    hglue hcount

theorem hsum_of_event_data_of_uncutCappingRealization_of_retained_of_discarded
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (hS : isSphereTwoTimesCircleFactor S) (hcap : E.UncutCappingRealization)
    (hret : E.CappedRetainedPresentationRealization)
    (hdisc : E.CappedDiscardedPresentationRealization)
    (hglue : E.cutComponentGluing) (hcount : E.cutCapSummandCountDetermined) :
    E.sphericalGraphSumRealization S :=
  E.hsum_of_event_data_of_uncutCappingRealization S hS hcap
    (E.cappedPresentationRealization_of_retained_of_discarded hret hdisc) hglue hcount

theorem sphericalGraphSumRealization_iff_cutCapSummandFrontier_of_summandCountUnique
    (E : SphericalCutCapTransition M Q) (S : ConnectedClosedOrientedManifold.{u} 3)
    (hS : isSphereTwoTimesCircleFactor S)
    (huniq : ∀ L : List (ConnectedClosedOrientedManifold.{u} 3),
      finiteConnectedSumSummandCountUnique L) :
    E.sphericalGraphSumRealization S ↔ E.cutCapSummandFrontier := by
  constructor
  · intro hex
    exact ⟨E.noTubeRealization_of_componentConnectedSumDecomposition
        (E.componentConnectedSumDecomposition_of_sphericalGraphSumRealization S hS hex),
      E.cutComponentGluing_iff_cutComponentCanonicalGluing.mpr
        (E.cutComponentCanonicalGluing_of_sphericalGraphSumRealization hS hex),
      E.cutCapSummandCountDetermined_of_sphericalGraphSumRealization_of_summandCountUnique
        hS hex huniq⟩
  · exact E.sphericalGraphSumRealization_of_cutCapSummandFrontier S hS

theorem cutComponentRealization_of_cutCapSummandFrontier
    (E : SphericalCutCapTransition M Q) (h : E.cutCapSummandFrontier) :
    E.cutComponentRealization :=
  E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined h.2.1 h.2.2

theorem localReconstruction_of_cutCapSummandFrontier
    (E : SphericalCutCapTransition M Q) (h : E.cutCapSummandFrontier) :
    E.localReconstruction :=
  E.localReconstruction_of_noTubeRealization_of_cutComponentGluing_of_cutCapSummandCountDetermined
    h.1 h.2.1 h.2.2

end SphericalCutCapTransition

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

end DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

end DifferentialGeometry.RicciFlow.Surgery.Topology
