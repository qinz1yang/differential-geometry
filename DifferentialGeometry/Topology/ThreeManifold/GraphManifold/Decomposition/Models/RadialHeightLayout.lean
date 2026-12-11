module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialCircleRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialHeightRelative
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusSlimCores

public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

theorem radial_cusp_interior :
    interior (range RadialTorusCusp.cuspToCarrier) = {p | -(1 / 4 : ℝ) < height p} := by
  rw [RadialTorusCusp.cuspToCarrier_range]
  exact height_interior_ge _ (by norm_num) (by norm_num)

theorem radial_slim_interior :
    interior (range RadialTorusSlim.slimToCarrier) =
      {p | -(1 / 2 : ℝ) < height p ∧ height p < -(1 / 4 : ℝ)} := by
  rw [RadialTorusSlim.slimToCarrier_range]
  exact height_interior_band _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem radial_slim_relative :
    Topology.relInterior {p : carrier.Carrier | height p ≤ -(1 / 4 : ℝ)} (range RadialTorusSlim.slimToCarrier) =
      {p | -(1 / 2 : ℝ) < height p ∧ height p ≤ -(1 / 4 : ℝ)} := by
  rw [RadialTorusSlim.slimToCarrier_range]
  exact height_relInt_band _ _ (by norm_num) (by norm_num) (by norm_num)

theorem radial_second_remainder :
    {p : carrier.Carrier | height p ≤ -(1 / 4 : ℝ)} \
      Topology.relInterior {p : carrier.Carrier | height p ≤ -(1 / 4 : ℝ)} (range RadialTorusSlim.slimToCarrier) =
        {p | height p ≤ -(1 / 2 : ℝ)} := by
  rw [radial_slim_relative]
  ext p
  simp only [mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hn⟩
    by_contra hs
    exact hn ⟨not_le.mp hs, hu⟩
  · intro hs
    constructor
    · exact le_trans hs (by norm_num)
    · rintro ⟨h, _⟩
      exact absurd hs (not_le.mpr h)

theorem radial_first_remainder :
    zeroCuspComplement RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores =
      {p : carrier.Carrier | height p ≤ -(1 / 4 : ℝ)} := by
  have hz : (⋃ i, range (RadialTorusSlimCores.radialZeros.piece i).map) = (∅ : Set carrier.Carrier) := by
    ext p
    simp only [mem_iUnion, mem_range, mem_empty_iff_false, iff_false]
    rintro ⟨i, _, _⟩
    exact Fin.elim0 i
  have hc : (⋃ b, range (RadialTorusCores.radialCuspCores.piece b).map) = range RadialTorusCusp.cuspToCarrier := by
    ext p
    constructor
    · intro hp
      obtain ⟨b, hb⟩ := mem_iUnion.mp hp
      exact hb
    · intro hp
      exact mem_iUnion.mpr ⟨0, hp⟩
  unfold zeroCuspComplement
  rw [hz, empty_union, hc, radial_cusp_interior]
  ext p
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt]

theorem radial_slim_union : RadialTorusSlimCores.radialSlims.union = range RadialTorusSlim.slimToCarrier := by
  unfold SlimPieces.union
  ext p
  constructor
  · intro hp
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    exact hj
  · intro hp
    exact mem_iUnion.mpr ⟨(0 : Fin 1), hp⟩

theorem radialSlimRegion_eq_height_le : slimExcisedRegion RadialTorusSlimCores.radialSlims =
    {p : carrier.Carrier | height p ≤ -(1 / 2 : ℝ)} := by
  unfold slimExcisedRegion
  rw [radial_first_remainder, radial_slim_union, radial_second_remainder]

theorem radial_edge_height : RadialEdgeBundle.radialEdgeBundle.edgePiece =
    {p : carrier.Carrier | height p ≤ -(3 / 4 : ℝ)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.2
  · intro hp
    change height p ≤ -(3 / 4 : ℝ) at hp
    have hn : height p < 0 := lt_of_le_of_lt hp (by norm_num)
    exact ⟨⟨p, hn⟩, ⟨mem_univ _, hp⟩, rfl⟩

theorem radial_edge_relative : Topology.relInterior (slimExcisedRegion RadialTorusSlimCores.radialSlims) RadialEdgeBundle.radialEdgeBundle.edgePiece =
    {p : carrier.Carrier | height p < -(3 / 4 : ℝ)} := by
  rw [radialSlimRegion_eq_height_le, radial_edge_height,
    height_relInt_le _ _ (by norm_num) (by norm_num) (by norm_num)]
  ext p
  constructor
  · exact And.left
  · intro hp
    change height p < -(3 / 4 : ℝ) at hp
    exact ⟨hp, le_trans hp.le (by norm_num)⟩

theorem radialThirdRegion_eq_circleRegion : edgeExcisedRegion RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle =
    radialCircleBundle.region := by
  unfold edgeExcisedRegion
  rw [radial_edge_relative, radialSlimRegion_eq_height_le, radialCircleBundle_region]
  ext p
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  exact and_comm

theorem radialSlimRegion_frontier_eq_height : frontier (slimExcisedRegion RadialTorusSlimCores.radialSlims) =
    {p : carrier.Carrier | height p = -(1 / 2 : ℝ)} := by
  rw [radialSlimRegion_eq_height_le]
  have hc : IsClosed {p : carrier.Carrier | height p ≤ -(1 / 2 : ℝ)} :=
    isClosed_le height_continuous continuous_const
  rw [frontier, hc.closure_eq, height_interior_le _ (by norm_num) (by norm_num)]
  ext p
  simp only [mem_sdiff, mem_ofPred_eq, not_lt]
  constructor
  · intro hp
    exact le_antisymm hp.1 hp.2
  · intro hp
    exact ⟨hp.le, hp.ge⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
