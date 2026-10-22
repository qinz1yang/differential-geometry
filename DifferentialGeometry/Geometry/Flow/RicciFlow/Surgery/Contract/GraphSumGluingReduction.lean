import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Separation.Connected
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory
import DifferentialGeometry.Topology.ThreeManifold.CutCapGraphSumFrontier

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem componentSumInput_of_graphSumRealization
    (H : DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u})
    (h : ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).graphSumRealization) :
    ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).componentConnectedSumDecomposition :=
  fun i =>
    (H.cutCapTrace.transition i).componentConnectedSumDecomposition_of_graphSumRealization (h i)

theorem componentSumInput_iff_graphSumRealization
    (H : DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u}) :
    (∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).componentConnectedSumDecomposition) ↔
      ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).graphSumRealization :=
  forall_congr' fun i =>
    ((H.cutCapTrace.transition i).graphSumRealization_iff_componentConnectedSumDecomposition).symm

theorem componentSumInput_of_noTubeRealization_of_cutGraphSumRealization
    (H : DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u})
    (hr : ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).NoTubeRealization)
    (h : ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).cutGraphSumRealization) :
    ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).componentConnectedSumDecomposition :=
  fun i => by
    let E := H.cutCapTrace.transition i
    exact E.componentConnectedSumDecomposition_of_graphSumRealization
      (E.graphSumRealization_iff_noTubeRealization_and_cutGraphSumRealization.mpr ⟨hr i, h i⟩)

theorem graphSumRealization_of_isEmpty_tubeIndex
    (H : DifferentialGeometry.RicciFlow.Surgery.FiniteSurgeryHistory.{u})
    (hemp : ∀ i : Fin H.eventCount, IsEmpty (H.cutCapTrace.transition i).tubes.Index)
    (hr : ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).NoTubeRealization) :
    ∀ i : Fin H.eventCount, (H.cutCapTrace.transition i).graphSumRealization :=
  fun i =>
    @DifferentialGeometry.Topology.SphericalCutCapTransition.graphSumRealization_of_isEmpty_index
      _ _ (H.cutCapTrace.transition i) (hemp i) (hr i)

end DifferentialGeometry.RicciFlow.Surgery.Topology
