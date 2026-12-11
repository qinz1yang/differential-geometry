module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeBundle

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable (Z : ZeroDomains Wc)

theorem edgeModels_counts :
    (SolidTorusEdgeBundle.edgeComponentModels Z).intervalCount = 1 ∧ (SolidTorusEdgeBundle.edgeComponentModels Z).circleCount = 0 :=
  ⟨rfl, rfl⟩

theorem edgeHandle_endDisk (b : Bool) :
    edgeHandle.endDisk b =
      (SolidTorusEdgeBundle.edgeBundle Z).disk ((SolidTorusEdgeBundle.edgeComponentModels Z).endpointEquiv ((0 : Fin 1), b)).1 :=
  (SolidTorusEdgeBundle.edgeComponentModels Z).intervalTriv_disk (0 : Fin 1) (iccEnd b)

theorem edgeHandle_endDisks_disjoint :
    Disjoint (edgeHandle.endDisk false) (edgeHandle.endDisk true) := by
  rw [disjoint_iff_inter_eq_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨a, ha⟩ := hy.1
  obtain ⟨b, hb⟩ := hy.2
  have heq := edgeHandle.injective (ha.trans hb.symm)
  have hend := congrArg (fun z : ClosedCell 2 × Icc (0 : ℝ) 1 => z.2.val) heq
  norm_num [iccEnd] at hend

theorem edgeHandle_range :
    range edgeHandle.map =
      (SolidTorusEdgeBundle.edgeBundle Z).wholeComponent
        ((SolidTorusEdgeBundle.edgeComponentModels Z).componentEquiv (Sum.inl (0 : Fin 1))) :=
  (SolidTorusEdgeBundle.edgeComponentModels Z).intervalTriv_range (0 : Fin 1)

theorem edgePiece_eq_handle : (SolidTorusEdgeBundle.edgeBundle Z).edgePiece = range edgeHandle.map := by
  rw [edgeHandle_range Z]
  ext y
  constructor
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    refine ⟨x, ⟨?_, hh⟩, rfl⟩
    change _ ∈ (SolidTorusEdgeBundle.cbaseComp.1)
    rw [SolidTorusEdgeBundle.cbaseComp_val]
    exact hc
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    refine ⟨x, ⟨?_, hh⟩, rfl⟩
    have hc' : (SolidTorusEdgeBundle.edgeBundle Z).proj x ∈ SolidTorusEdgeBundle.cbaseComp.1 := hc
    rw [SolidTorusEdgeBundle.cbaseComp_val] at hc'
    exact hc'

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
