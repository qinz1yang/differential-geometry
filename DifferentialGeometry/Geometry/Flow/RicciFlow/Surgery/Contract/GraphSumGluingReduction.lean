module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Set.IsoIoo
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteHistory.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CutCapGraphSumFrontier

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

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

end DifferentialGeometry.RicciFlow.Surgery.Contract
