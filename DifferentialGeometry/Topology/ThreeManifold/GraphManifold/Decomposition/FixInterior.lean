module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem mem_interior_of_not_mem_boundary {x : W.Carrier}
    (hx : x ∉ W.model.boundary W.Carrier) : x ∈ (W.interior : Set W.Carrier) := by
  change W.model.IsInteriorPoint x
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact hx

theorem torusMap_mem_interior_zeroCusp (Z : ZeroDomains W) (C : CuspCores W E) (b : Fin n)
    (t : Torus) :
    E.torusMap b t ∈ interior ((⋃ i, range (Z.piece i).map) ∪ ⋃ b, range (C.piece b).map) := by
  have hsrc : (t, halfZero) ∈ (E.collar b).source := by
    rw [E.source_eq b]
    change (0 : ℝ) < 1
    norm_num
  have hsub : (E.collar b).target ⊆
      (⋃ i, range (Z.piece i).map) ∪ ⋃ b, range (C.piece b).map :=
    (C.collar_owned b).trans ((subset_iUnion (fun b => range (C.piece b).map) b).trans
      subset_union_right)
  exact interior_maximal hsub (E.collar b).open_target ((E.collar b).map_source hsrc)

theorem zeroCuspComplement_subset_interior (Z : ZeroDomains W) (C : CuspCores W E) :
    zeroCuspComplement Z C ⊆ (W.interior : Set W.Carrier) := by
  intro x hx
  by_contra hxi
  have hb : x ∈ W.model.boundary W.Carrier := by
    by_contra hb
    exact hxi (mem_interior_of_not_mem_boundary hb)
  rw [C.ports] at hb
  obtain ⟨b, t, rfl⟩ := mem_iUnion.1 hb
  exact hx (torusMap_mem_interior_zeroCusp Z C b t)

theorem slimExcisedRegion_subset_zeroCuspComplement {Z : ZeroDomains W} {C : CuspCores W E}
    (S : SlimPieces W Z C) : slimExcisedRegion S ⊆ zeroCuspComplement Z C :=
  sdiff_subset

theorem edgeExcisedRegion_subset_slimExcisedRegion {Z : ZeroDomains W} {C : CuspCores W E}
    (S : SlimPieces W Z C) (P : EdgeBundle W) : edgeExcisedRegion S P ⊆ slimExcisedRegion S :=
  sdiff_subset

theorem slimExcisedRegion_subset_interior {Z : ZeroDomains W} {C : CuspCores W E}
    (S : SlimPieces W Z C) : slimExcisedRegion S ⊆ (W.interior : Set W.Carrier) :=
  (slimExcisedRegion_subset_zeroCuspComplement S).trans (zeroCuspComplement_subset_interior Z C)

theorem edgeExcisedRegion_subset_interior {Z : ZeroDomains W} {C : CuspCores W E}
    (S : SlimPieces W Z C) (P : EdgeBundle W) : edgeExcisedRegion S P ⊆ (W.interior : Set W.Carrier) :=
  (edgeExcisedRegion_subset_slimExcisedRegion S P).trans (slimExcisedRegion_subset_interior S)

theorem isClosed_zeroCuspComplement (Z : ZeroDomains W) (C : CuspCores W E) : IsClosed (zeroCuspComplement Z C) :=
  isOpen_interior.isClosed_compl

theorem isClosed_slimExcisedRegion {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C) :
    IsClosed (slimExcisedRegion S) := by
  have h : slimExcisedRegion S = (Subtype.val : zeroCuspComplement Z C → W.Carrier) ''
      (interior ((Subtype.val : zeroCuspComplement Z C → W.Carrier) ⁻¹' S.union))ᶜ := by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
    rfl
  rw [h]
  exact (isClosed_zeroCuspComplement Z C).isClosedMap_subtype_val _ isOpen_interior.isClosed_compl

theorem Junctions.residualBoundary_subset_interior {Z : ZeroDomains W} {C : CuspCores W E}
    {S : SlimPieces W Z C} {P : EdgeBundle W} {R : CircleBundle W}
    (J : Junctions W E Z C S P R) : S.residualBoundary ⊆ (W.interior : Set W.Carrier) := by
  rw [← J.frontier_slimExcisedRegion_eq_residualBoundary]
  exact (isClosed_slimExcisedRegion S).frontier_subset.trans (slimExcisedRegion_subset_interior S)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
