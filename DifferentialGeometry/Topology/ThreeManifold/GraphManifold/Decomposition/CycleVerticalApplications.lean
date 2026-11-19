module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleVertical
public import DifferentialGeometry.Analysis.LinearAlgebra.Rank

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsCycleVerticalApplications : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothCycleVerticalApplications : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem handle_vertical_subset_region_diff_interior (h : Fin D.handleCount) :
    (D.handle h).vertical ⊆ D.circ.region \ interior D.circ.region := by
  intro z hz
  refine ⟨D.handle_vertical_subset_region h hz, fun hint => ?_⟩
  obtain ⟨p, -, rfl⟩ := hz
  obtain ⟨w, hw1, hw2⟩ := inter_interior_range_nonempty DifferentialGeometry.Analysis.finrank_euclideanTwo_prod_euclideanOne
    (D.handle h).smooth (D.handle h).mfderiv_bijective isOpen_interior ⟨_, hint, ⟨p, rfl⟩⟩
  exact Set.disjoint_left.mp (D.circ_handle_disjoint h) hw1 hw2

theorem handle_vertical_not_mem_otherPieces (h : Fin D.handleCount) {x : ClosedCell 2}
    (hx : x ∈ diskRim) {t : Icc (0 : ℝ) 1} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    (D.handle h).map (x, t) ∉ D.otherPieces h := fun hC =>
  D.false_of_vertical_mem_otherPieces h hx ht0 ht1
    (D.handle_vertical_subset_region h ⟨(x, t), ⟨hx, mem_univ _⟩, rfl⟩) hC

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
