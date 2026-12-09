module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeNeighbourhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersAdapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceAtlas
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChain
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainWitness

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphere_finite_circleFace : Finite (sphereRowsW sphereJunctions).CircleFace :=
  Rows.finite_circleFace _

theorem sphere_circleFace_card : Nat.card (sphereRowsW sphereJunctions).CircleFace = 4 := by
  rw [← Nat.card_congr (sphereGlobalFacesW sphereJunctions).actualFace]
  change Nat.card (Fin 4) = 4
  simp

theorem sphere_isCompact_baseTrace (f : (sphereRowsW sphereJunctions).CircleFace) :
    IsCompact ((sphereRowsW sphereJunctions).baseTrace f) :=
  Rows.isCompact_baseTrace _ f

theorem sphere_frontier_eq_iUnion :
    frontier (sphereRowsW sphereJunctions).circle.cbase =
      ⋃ f, (sphereRowsW sphereJunctions).baseTrace f :=
  Rows.frontier_cbase_eq_iUnion_baseTrace _

theorem sphere_corner_labels (e : (sphereRowsW sphereJunctions).edge.EdgeEnd) :
    {f : (sphereRowsW sphereJunctions).CircleFace |
      (sphereRowsW sphereJunctions).junctions.rimBase e.1 ∈
        (sphereRowsW sphereJunctions).baseTrace f}.ncard = 2 :=
  Rows.ncard_labels_rimBase _ e

theorem sphere_ncard_labels_le_two (c : (sphereRowsW sphereJunctions).circle.Base) :
    {f : (sphereRowsW sphereJunctions).CircleFace |
      c ∈ (sphereRowsW sphereJunctions).baseTrace f}.ncard ≤ 2 :=
  Rows.ncard_labels_le_two _ c

theorem sphere_residualSet_inter_region (G : (sphereRowsW sphereJunctions).slim.ResidualFace) :
    (sphereRowsW sphereJunctions).slim.residualSet G ∩ (sphereRowsW sphereJunctions).circle.region =
      (sphereRowsW sphereJunctions).circle.tube
        ((sphereRowsW sphereJunctions).baseTrace (.horizontal G)) :=
  Rows.residualSet_inter_region_eq_tube _ G

theorem sphere_corner_atlas (e : (sphereRowsW sphereJunctions).edge.EdgeEnd) :
    ∃ V : TopologicalSpace.Opens (sphereRowsW sphereJunctions).circle.Base,
      (sphereRowsW sphereJunctions).junctions.rimBase e.1 ∈ V ∧
      (V : Set (sphereRowsW sphereJunctions).circle.Base) ⊆
        (sphereRowsW sphereJunctions).labelledTubes.base e ∧
      (∀ c ∈ V, c ∈ (sphereRowsW sphereJunctions).circle.cbase ↔
        0 ≤ ((sphereRowsW sphereJunctions).labelledTubes.chart e c).1 ∧
          0 ≤ ((sphereRowsW sphereJunctions).labelledTubes.chart e c).2) ∧
      (∀ c ∈ V, c ∈ (sphereRowsW sphereJunctions).baseTrace (.vertical e.component) ↔
        c ∈ (sphereRowsW sphereJunctions).circle.cbase ∧
          ((sphereRowsW sphereJunctions).labelledTubes.chart e c).1 = 0) ∧
      (∀ c ∈ V, c ∈ (sphereRowsW sphereJunctions).baseTrace
          (.horizontal ((sphereRowsW sphereJunctions).junctions.horizontal e)) ↔
        c ∈ (sphereRowsW sphereJunctions).circle.cbase ∧
          ((sphereRowsW sphereJunctions).labelledTubes.chart e c).2 = 0) ∧
      ∀ f : (sphereRowsW sphereJunctions).CircleFace, f ≠ .vertical e.component →
        f ≠ .horizontal ((sphereRowsW sphereJunctions).junctions.horizontal e) →
        Disjoint ((sphereRowsW sphereJunctions).baseTrace f)
          (V : Set (sphereRowsW sphereJunctions).circle.Base) :=
  Rows.exists_corner_atlas _ e

theorem sphere_globalFaces_zero_subset_frontier (f : (sphereGlobalFacesW sphereJunctions).Face) :
    {c | c ∈ (sphereRowsW sphereJunctions).circle.cbase ∧
        (sphereGlobalFacesW sphereJunctions).fn f c = 0} ⊆
      frontier (sphereRowsW sphereJunctions).circle.cbase := by
  rw [(sphereGlobalFacesW sphereJunctions).face_eq f]
  exact Rows.baseTrace_subset_frontier _ _

theorem sphere_globalFaces_fn_eq_zero_iff_mem_baseTrace {c : (sphereRowsW sphereJunctions).circle.Base}
    (hc : c ∈ (sphereRowsW sphereJunctions).circle.cbase)
    {f : (sphereGlobalFacesW sphereJunctions).Face} :
    (sphereGlobalFacesW sphereJunctions).fn f c = 0 ↔
      c ∈ (sphereRowsW sphereJunctions).baseTrace
        ((sphereGlobalFacesW sphereJunctions).actualFace f) := by
  rw [← (sphereGlobalFacesW sphereJunctions).face_eq f]
  exact ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩

theorem sphere_labelled_atlas {c : (sphereRowsW sphereJunctions).circle.Base}
    (hc : c ∈ frontier (sphereRowsW sphereJunctions).circle.cbase) :
    ∃ U : TopologicalSpace.Opens (sphereRowsW sphereJunctions).circle.Base, c ∈ U ∧
      ∃ (L : Finset (sphereRowsW sphereJunctions).CircleFace)
        (φ : (sphereRowsW sphereJunctions).CircleFace →
          (sphereRowsW sphereJunctions).circle.Base → ℝ),
        (∀ f, f ∈ L ↔ c ∈ (sphereRowsW sphereJunctions).baseTrace f) ∧ 1 ≤ L.card ∧
        L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c = 0 ∧
          (sphereRowsW sphereJunctions).baseTrace f ∩ U =
            {c' | c' ∈ U ∧ c' ∈ (sphereRowsW sphereJunctions).circle.cbase ∧ φ f c' = 0}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c w) ∧
        (sphereRowsW sphereJunctions).circle.cbase ∩ U =
          {c' | c' ∈ U ∧ ∀ f ∈ L, φ f c' ≤ 0} ∧
        ∀ f, f ∉ L → Disjoint ((sphereRowsW sphereJunctions).baseTrace f)
          (U : Set (sphereRowsW sphereJunctions).circle.Base) :=
  Rows.labelled_baseTrace_atlas _ hc

theorem sphere_safeNeighbourhoods :
    Nonempty (SafeNeighbourhoods (spherePreparedW sphereJunctions).rows) :=
  exists_safeNeighbourhoods _

theorem sphere_edgeEnd_card :
    Nat.card (spherePreparedW sphereJunctions).rows.edge.EdgeEnd = 4 := by
  rw [← Nat.card_congr (spherePreparedW sphereJunctions).rows.edgeModels.endpointEquiv]
  change Nat.card (Fin 2 × Bool) = 4
  simp

theorem sphere_rimBase_injective :
    Injective fun e : (spherePreparedW sphereJunctions).rows.edge.EdgeEnd =>
      (spherePreparedW sphereJunctions).rows.junctions.rimBase e.1 :=
  Rows.rimBase_injective _

theorem sphere_sharedSet_disjoint_edgePiece :
    Disjoint ((spherePreparedW sphereJunctions).rows.sharedSet sphereSharedFace)
      (spherePreparedW sphereJunctions).rows.edge.edgePiece :=
  Rows.sharedSet_disjoint_edgePiece (spherePreparedW sphereJunctions).rows
    sphereSharedFace

theorem sphere_sharedSet_disjoint_region :
    Disjoint ((spherePreparedW sphereJunctions).rows.sharedSet sphereSharedFace)
      (spherePreparedW sphereJunctions).rows.circle.region :=
  Rows.sharedSet_disjoint_region (spherePreparedW sphereJunctions).rows
    sphereSharedFace

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
