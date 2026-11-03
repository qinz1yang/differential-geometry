module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimFlowEdgeHandle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance diskChartsFEHA : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

variable {W : CompactCarrier.{u}}

theorem EdgeComponentModels.exists_edgeHandleLink {P : EdgeBundle W}
    (M : EdgeComponentModels P) (i : Fin M.intervalCount) :
    ∃ H : EdgeHandle W,
      range H.map = P.wholeComponent (M.componentEquiv (.inl i)) ∧
      (∀ w t, ∃ hx : H.map (w, t) ∈ P.source,
        P.proj ⟨H.map (w, t), hx⟩ = M.intervalBase i t) ∧
      (∀ t, range (fun w => H.map (w, t)) = P.disk (M.intervalBase i t)) ∧
      (∀ t, (fun w => H.map (w, t)) '' diskRim = P.rim (M.intervalBase i t)) := by
  obtain ⟨V, hV, φ, ε, hε, hrange, hφ, hφβ, hφinj, hφs, hφV, H, Hm, hHm, hwhole, hproj, hdisk, hrim, _⟩ :=
    M.exists_flowEdgeHandle i
  exact ⟨H, hwhole, hproj, hdisk, hrim⟩

theorem EdgeComponentModels.exists_edgeHandleFamily {P : EdgeBundle W}
    (M : EdgeComponentModels P) :
    ∃ H : Fin M.intervalCount → EdgeHandle W, ∀ i,
      range (H i).map = P.wholeComponent (M.componentEquiv (.inl i)) ∧
      (∀ w t, ∃ hx : (H i).map (w, t) ∈ P.source,
        P.proj ⟨(H i).map (w, t), hx⟩ = M.intervalBase i t) ∧
      (∀ t, range (fun w => (H i).map (w, t)) = P.disk (M.intervalBase i t)) ∧
      (∀ t, (fun w => (H i).map (w, t)) '' diskRim = P.rim (M.intervalBase i t)) := by
  exact ⟨fun i => (M.exists_edgeHandleLink i).choose,
    fun i => (M.exists_edgeHandleLink i).choose_spec⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
