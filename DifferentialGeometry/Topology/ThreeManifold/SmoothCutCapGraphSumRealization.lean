import DifferentialGeometry.Topology.ThreeManifold.CutCapCutSphericalGraphSumRealization
import DifferentialGeometry.Topology.ThreeManifold.CutCapEventSumRealization
import DifferentialGeometry.Topology.ThreeManifold.CutCapSummandCountAbelianizationRank
import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutCappingRealization
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventBridge
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Data.Nat.Nth
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

def cutCapSummandCountDeterminedOnCutComponents : Prop :=
  ∀ (C : ConnectedComponents M.Carrier), E.cutIndices C ≠ ∅ →
    ∀ (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
      E.CompleteEnumeration C L →
      (∀ F ∈ K, isSphereTwoTimesCircleFactor F) →
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (M.component C).toClosedOrientedManifold
        (finiteConnectedSum (L ++ K)).toClosedOrientedManifold) →
      K.length = (E.cutIndices C).card + 1 - L.length

theorem cutCapSummandCountDeterminedOnCutComponents_of_cutCapSummandCountDetermined
    (h : E.cutCapSummandCountDetermined) : E.cutCapSummandCountDeterminedOnCutComponents :=
  fun C _ => h C

theorem cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDeterminedOnCutComponents) :
    E.cutComponentRealization := by
  intro C hC L hL
  obtain ⟨K, hKfac, hdiff⟩ := hglue C hC L hL
  exact ⟨K, hcount C hC L K hL hKfac hdiff, hKfac, hdiff⟩

theorem componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDeterminedOnCutComponents) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_iff_cutComponentRealization.mpr
    (E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
      hglue hcount)

theorem graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDeterminedOnCutComponents) :
    E.graphSumRealization :=
  E.graphSumRealization_iff_cutComponentRealization.mpr
    (E.cutComponentRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
      hglue hcount)

theorem sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hglue : E.cutComponentGluing)
    (hcount : E.cutCapSummandCountDeterminedOnCutComponents) :
    E.sphericalGraphSumRealization S :=
  E.sphericalGraphSumRealization_of_componentConnectedSumDecomposition S hS
    (E.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
      hglue hcount)

theorem cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_componentConnectedSumDecomposition_of_cutCapFactorAbelianizationRationalFinite
    (h : E.componentConnectedSumDecomposition)
    (hfin : E.cutCapFactorAbelianizationRationalFinite) :
    E.cutComponentGluing ∧ E.cutCapSummandCountDeterminedOnCutComponents :=
  ⟨E.cutComponentGluing_of_cutComponentRealization
      (E.cutComponentRealization_of_componentConnectedSumDecomposition h),
    E.cutCapSummandCountDeterminedOnCutComponents_of_cutCapSummandCountDetermined
      (E.cutCapSummandCountDetermined_of_graphSumRealization_of_cutCapFactorAbelianizationRationalFinite
        (E.graphSumRealization_of_componentConnectedSumDecomposition h) hfin)⟩

theorem componentConnectedSumDecomposition_iff_cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_cutCapFactorAbelianizationRationalFinite
    (hfin : E.cutCapFactorAbelianizationRationalFinite) :
    E.componentConnectedSumDecomposition ↔
      E.cutComponentGluing ∧ E.cutCapSummandCountDeterminedOnCutComponents :=
  ⟨fun h =>
      E.cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_componentConnectedSumDecomposition_of_cutCapFactorAbelianizationRationalFinite
        h hfin,
    fun h =>
      E.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
        h.1 h.2⟩

theorem graphSumRealization_iff_cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_cutCapFactorAbelianizationRationalFinite
    (hfin : E.cutCapFactorAbelianizationRationalFinite) :
    E.graphSumRealization ↔
      E.cutComponentGluing ∧ E.cutCapSummandCountDeterminedOnCutComponents :=
  (E.graphSumRealization_iff_componentConnectedSumDecomposition).trans
    (E.componentConnectedSumDecomposition_iff_cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_cutCapFactorAbelianizationRationalFinite
      hfin)

theorem sphericalGraphSumRealization_iff_cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_cutCapFactorAbelianizationRationalFinite
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hfin : E.cutCapFactorAbelianizationRationalFinite) :
    E.sphericalGraphSumRealization S ↔
      E.cutComponentGluing ∧ E.cutCapSummandCountDeterminedOnCutComponents :=
  (E.sphericalGraphSumRealization_iff_componentConnectedSumDecomposition S hS).trans
    (E.componentConnectedSumDecomposition_iff_cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_cutCapFactorAbelianizationRationalFinite
      hfin)

theorem cutComponentGluing_of_cutComponentPieceGluing
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (h : E.cutComponentPieceGluing S) : E.cutComponentGluing :=
  E.cutComponentGluing_iff_cutComponentCanonicalGluing.mpr
    ((E.cutComponentCanonicalGluing_iff_sphericalSummandCompletion S hS).mpr
      ((E.sphericalSummandCompletion_iff_cutComponentPieceGluing S hinj).mpr h))

theorem componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (S : ConnectedClosedOrientedManifold.{u} 3) (hS : isSphereTwoTimesCircleFactor S)
    (hinj : ∀ C : ConnectedComponents M.Carrier, Function.Injective (E.cappedFactor C))
    (hpiece : E.cutComponentPieceGluing S)
    (hcount : E.cutCapSummandCountDeterminedOnCutComponents) :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (E.cutComponentGluing_of_cutComponentPieceGluing S hS hinj hpiece) hcount

theorem cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_isEmpty_index
    [IsEmpty E.tubes.Index] :
    E.cutComponentGluing ∧ E.cutCapSummandCountDeterminedOnCutComponents :=
  ⟨E.cutComponentGluing_of_forall_cutIndices_eq_empty
      fun C => E.cutIndices_eq_empty_of_isEmpty_index C,
    fun C hC => absurd (E.cutIndices_eq_empty_of_isEmpty_index C) hC⟩

theorem componentConnectedSumDecomposition_of_isEmpty_tubeIndex [IsEmpty E.tubes.Index] :
    E.componentConnectedSumDecomposition :=
  E.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (E.cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_isEmpty_index).1
    (E.cutComponentGluing_and_cutCapSummandCountDeterminedOnCutComponents_of_isEmpty_index).2

end SphericalCutCapTransition

theorem not_finiteConnectedSumSummandCountUniqueRaw
    (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    ¬ finiteConnectedSumSummandCountUniqueRaw L := by
  intro h
  have hlen := h [] [standardThreeSphereLift.{u}] (by
    simpa using (finiteConnectedSum_append_standardThreeSphereLift_orientedDiffeomorph L).map fun ρ => ρ.symm)
  simp at hlen

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology (SphericalCutCapTransition)

variable {P Q D N : OrientedThreeStage.{u}} {a s : ℝ}

theorem SmoothCutCapTransition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).componentConnectedSumDecomposition :=
  SphericalCutCapTransition.componentConnectedSumDecomposition_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ hglue hcount

theorem SmoothCutCapTransition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).graphSumRealization :=
  SphericalCutCapTransition.graphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ hglue hcount

theorem SmoothCutCapTransition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hglue : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentGluing)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).sphericalGraphSumRealization S :=
  SphericalCutCapTransition.sphericalGraphSumRealization_of_cutComponentGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ S hS hglue hcount

theorem SmoothCutCapTransition.componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    (X : SmoothCutCapTransition P Q D N) (h : SmoothCutCapCompletion X)
    (S : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (hS : DifferentialGeometry.Topology.isSphereTwoTimesCircleFactor S)
    (hinj : ∀ C : ConnectedComponents P.toClosedOrientedManifold.Carrier,
      Function.Injective ((SphericalCutCapTransition.ofSmoothCutCapTransition X h).cappedFactor C))
    (hpiece : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutComponentPieceGluing S)
    (hcount : (SphericalCutCapTransition.ofSmoothCutCapTransition X h).cutCapSummandCountDeterminedOnCutComponents) :
    (SphericalCutCapTransition.ofSmoothCutCapTransition X h).componentConnectedSumDecomposition :=
  SphericalCutCapTransition.componentConnectedSumDecomposition_of_cutComponentPieceGluing_of_cutCapSummandCountDeterminedOnCutComponents
    _ S hS hinj hpiece hcount

namespace RetainedCoreEventData

end RetainedCoreEventData

end DifferentialGeometry.RicciFlow.Surgery.Topology
