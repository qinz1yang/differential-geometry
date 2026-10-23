import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeModelsSTR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable (Z : ZeroDomains Wc)

theorem edgeModels_counts_STR :
    (edgeComponentModels_STR Z).intervalCount = 1 ∧ (edgeComponentModels_STR Z).circleCount = 0 :=
  ⟨rfl, rfl⟩

theorem edgeHandle_endDisk_STR (b : Bool) :
    edgeHandle_STR.endDisk b =
      (edgeBundle_STR Z).disk ((edgeComponentModels_STR Z).endpointEquiv ((0 : Fin 1), b)).1 :=
  (edgeComponentModels_STR Z).intervalTriv_disk (0 : Fin 1) (iccEnd b)

theorem edgeHandle_endDisks_disjoint_STR :
    Disjoint (edgeHandle_STR.endDisk false) (edgeHandle_STR.endDisk true) := by
  rw [disjoint_iff_inter_eq_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨a, ha⟩ := hy.1
  obtain ⟨b, hb⟩ := hy.2
  have heq := edgeHandle_STR.injective (ha.trans hb.symm)
  have hend := congrArg (fun z : ClosedCell 2 × Icc (0 : ℝ) 1 => z.2.val) heq
  norm_num [iccEnd] at hend

theorem edgeHandle_range_STR :
    range edgeHandle_STR.map =
      (edgeBundle_STR Z).wholeComponent
        ((edgeComponentModels_STR Z).componentEquiv (Sum.inl (0 : Fin 1))) :=
  (edgeComponentModels_STR Z).intervalTriv_range (0 : Fin 1)

theorem edgePiece_eq_handle_STR : (edgeBundle_STR Z).edgePiece = range edgeHandle_STR.map := by
  rw [edgeHandle_range_STR Z]
  ext y
  constructor
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    refine ⟨x, ⟨?_, hh⟩, rfl⟩
    change _ ∈ (cbaseComp_STR.1)
    rw [cbaseComp_val_STR]
    exact hc
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    refine ⟨x, ⟨?_, hh⟩, rfl⟩
    have hc' : (edgeBundle_STR Z).proj x ∈ cbaseComp_STR.1 := hc
    rw [cbaseComp_val_STR] at hc'
    exact hc'

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
