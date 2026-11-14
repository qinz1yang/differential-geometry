module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateSides
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateSphereFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapped
public import DifferentialGeometry.Topology.Covering.FibreLabel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace PortRestriction

variable {Q : CompactCarrier.{u}} {m : ℕ} (T : BoundaryTori Q m) (DQ : Q.Components)

theorem torusMap_mem_target (a : Fin m) (t : Torus) : T.torusMap a t ∈ (T.collar a).target :=
  (T.collar a).map_source ((T.source_eq a).symm ▸ zero_mem_halfCollarSource t)

theorem target_subset_piece_of_mem (a : Fin m) {i : Fin DQ.count} {x : Q.Carrier}
    (hx : x ∈ (T.collar a).target) (hxi : x ∈ (DQ.piece i : Set Q.Carrier)) :
    (T.collar a).target ⊆ (DQ.piece i : Set Q.Carrier) := by
  obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem_target_of_source_eq _ (T.source_eq a) hx
  exact target_subset_piece_of_source_eq DQ (T.collar a) (T.source_eq a)
    ((T.source_eq a).symm ▸ hp) hxi

theorem existsUnique_piece (a : Fin m) :
    ∃! i, (T.collar a).target ⊆ (DQ.piece i : Set Q.Carrier) := by
  let t : Torus := (1, 1)
  obtain ⟨i, hi⟩ := exists_mem_componentsPiece DQ (T.torusMap a t)
  refine ⟨i, target_subset_piece_of_mem T DQ a (torusMap_mem_target T a t) hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (DQ.disjoint hne) (hj (torusMap_mem_target T a t)) hi

def portPiece (a : Fin m) : Fin DQ.count :=
  (existsUnique_piece T DQ a).exists.choose

theorem target_subset_portPiece (a : Fin m) :
    (T.collar a).target ⊆ (DQ.piece (portPiece T DQ a) : Set Q.Carrier) :=
  (existsUnique_piece T DQ a).exists.choose_spec

variable {T DQ} in
theorem portPiece_eq_iff {a : Fin m} {i : Fin DQ.count} :
    portPiece T DQ a = i ↔ (T.collar a).target ⊆ (DQ.piece i : Set Q.Carrier) :=
  ⟨fun h => h ▸ target_subset_portPiece T DQ a,
    fun h => (existsUnique_piece T DQ a).unique (target_subset_portPiece T DQ a) h⟩

abbrev ComponentPorts (i : Fin DQ.count) : Type :=
  {a : Fin m // portPiece T DQ a = i}

def componentPortEquiv (i : Fin DQ.count) :
    Fin (Fintype.card (ComponentPorts T DQ i)) ≃ ComponentPorts T DQ i :=
  (Fintype.equivFin _).symm

theorem target_subset_of_port (i : Fin DQ.count) (a : ComponentPorts T DQ i) :
    (T.collar a.1).target ⊆ (DQ.piece i : Set Q.Carrier) :=
  portPiece_eq_iff.mp a.2

def portCollar (i : Fin DQ.count) (a : ComponentPorts T DQ i) :
    PartialDiffeomorph halfCollarModel Q.model (Torus × EuclideanHalfSpace 1) (DQ.piece i) ∞ :=
  codRestrictOpens (T.collar a.1) (DQ.piece i) (DQ.connected i).toNonempty

theorem portCollar_source (i : Fin DQ.count) (a : ComponentPorts T DQ i) :
    (portCollar T DQ i a).source = halfCollarSource :=
  (codRestrictOpens_source _ _ _ (target_subset_of_port T DQ i a)).trans (T.source_eq a.1)

theorem portCollar_target (i : Fin DQ.count) (a : ComponentPorts T DQ i) :
    (portCollar T DQ i a).target = Subtype.val ⁻¹' (T.collar a.1).target :=
  codRestrictOpens_target _ _ _

theorem portCollar_apply (i : Fin DQ.count) (a : ComponentPorts T DQ i)
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    (portCollar T DQ i a p : Q.Carrier) = T.collar a.1 p :=
  codRestrictOpens_apply _ _ _ (target_subset_of_port T DQ i a
    ((T.collar a.1).map_source' ((T.source_eq a.1).symm ▸ hp)))

def restrictComponent (i : Fin DQ.count) :
    BoundaryTori (DifferentialGeometry.Topology.componentCarrier Q DQ i) (Fintype.card (ComponentPorts T DQ i)) where
  collar a := portCollar T DQ i (componentPortEquiv T DQ i a)
  source_eq a := portCollar_source T DQ i _
  boundary_zero a t := by
    refine (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (I := Q.model)
      (u := DQ.piece i)).mpr ?_
    have h := T.boundary_zero (componentPortEquiv T DQ i a).1 t
    rw [← portCollar_apply T DQ i _ (zero_mem_halfCollarSource t)] at h
    exact h
  disjoint a b hab := by
    change Disjoint (portCollar T DQ i _).target (portCollar T DQ i _).target
    rw [portCollar_target, portCollar_target]
    exact (T.disjoint fun e => hab ((componentPortEquiv T DQ i).injective (Subtype.ext e))).preimage _

theorem restrictComponent_collar_apply (i : Fin DQ.count)
    (a : Fin (Fintype.card (ComponentPorts T DQ i))) {p : Torus × EuclideanHalfSpace 1}
    (hp : p ∈ halfCollarSource) :
    ((restrictComponent T DQ i).collar a p).val = T.collar (componentPortEquiv T DQ i a).1 p :=
  portCollar_apply T DQ i _ hp

theorem restrictComponent_collar_target (i : Fin DQ.count)
    (a : Fin (Fintype.card (ComponentPorts T DQ i))) :
    ((restrictComponent T DQ i).collar a).target =
      Subtype.val ⁻¹' (T.collar (componentPortEquiv T DQ i a).1).target :=
  portCollar_target T DQ i _

theorem restrictComponent_torusMap (i : Fin DQ.count)
    (a : Fin (Fintype.card (ComponentPorts T DQ i))) (t : Torus) :
    ((restrictComponent T DQ i).torusMap a t).val = T.torusMap (componentPortEquiv T DQ i a).1 t :=
  portCollar_apply T DQ i _ (zero_mem_halfCollarSource t)

theorem boundary_restrictComponent (hT : Q.model.boundary Q.Carrier = T.image)
    (i : Fin DQ.count) :
    (DifferentialGeometry.Topology.componentCarrier Q DQ i).model.boundary
        (DifferentialGeometry.Topology.componentCarrier Q DQ i).Carrier =
      (restrictComponent T DQ i).image := by
  ext x
  constructor
  · intro hx
    have hx' : x.val ∈ Q.model.boundary Q.Carrier :=
      (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val (I := Q.model)
        (u := DQ.piece i)).mp hx
    rw [hT] at hx'
    obtain ⟨a, t, hat⟩ := mem_iUnion.mp hx'
    have ha : portPiece T DQ a = i := by
      by_contra hne
      have hmem := target_subset_portPiece T DQ a (torusMap_mem_target T a t)
      rw [hat] at hmem
      exact Set.disjoint_left.mp (DQ.disjoint hne) hmem x.property
    refine mem_iUnion.mpr ⟨(componentPortEquiv T DQ i).symm ⟨a, ha⟩, t, Subtype.ext ?_⟩
    rw [restrictComponent_torusMap, Equiv.apply_symm_apply]
    exact hat
  · intro hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hx
    exact (restrictComponent T DQ i).boundary_zero j t

theorem sum_card_componentPorts :
    ∑ i, Fintype.card (ComponentPorts T DQ i) = m := by
  simp only [Fintype.card_subtype]
  rw [← Finset.card_eq_sum_card_fiberwise (f := portPiece T DQ) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.card_fin m

end PortRestriction

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : BoundaryTori W n}
  (X : SphereCutCapped W S E) (DQ : X.Q.Components)

abbrev componentTori (i : Fin DQ.count) :=
  PortRestriction.restrictComponent X.capping.retained DQ i

theorem componentTori_collar (i : Fin DQ.count)
    (a : Fin (Fintype.card (PortRestriction.ComponentPorts X.capping.retained DQ i)))
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    ((X.componentTori DQ i).collar a p).val =
        X.capping.retained.collar
          (PortRestriction.componentPortEquiv X.capping.retained DQ i a).1 p ∧
      X.capping.retained.collar (PortRestriction.componentPortEquiv X.capping.retained DQ i a).1 p =
        X.capping.core (X.B.tori.collar
          (PortRestriction.componentPortEquiv X.capping.retained DQ i a).1 p) :=
  ⟨PortRestriction.restrictComponent_collar_apply _ DQ i a hp,
    X.capping.retained_collar _ p hp⟩

theorem componentTori_fold (i : Fin DQ.count)
    (a : Fin (Fintype.card (PortRestriction.ComponentPorts X.capping.retained DQ i)))
    {p : Torus × EuclideanHalfSpace 1} (hp : p ∈ halfCollarSource) :
    X.fold (X.B.tori.collar (PortRestriction.componentPortEquiv X.capping.retained DQ i a).1 p) =
      E.collar (Fin.cast X.hn (PortRestriction.componentPortEquiv X.capping.retained DQ i a).1)
        p := by
  have h := X.tori (Fin.cast X.hn (PortRestriction.componentPortEquiv X.capping.retained DQ i a).1)
    p hp
  simpa using h

theorem componentTori_boundary (i : Fin DQ.count) :
    (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
        (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier =
      (X.componentTori DQ i).image :=
  PortRestriction.boundary_restrictComponent _ DQ X.capping.boundary_exhausted i

end SphereCutCapped

namespace CircleRegion

variable {W : CompactCarrier.{u}} (R : CircleRegion W) {ι : Type*} [TopologicalSpace ι]
  [DiscreteTopology ι] {O : Set R.domain} {lab : R.domain → ι}

theorem isPreconnected_proj_preimage (y : R.domain) :
    IsPreconnected (R.proj ⁻¹' {R.proj y}) :=
  Topology.IsInducing.subtypeVal.isPreconnected_image.mp (R.isPreconnected_fibre y)

theorem label_eq_of_proj_eq (hsat : ∀ x y, R.proj x = R.proj y → x ∈ O → y ∈ O)
    (hlab : ContinuousOn lab O) {x y : R.domain} (hx : x ∈ O) (hxy : R.proj x = R.proj y) :
    lab x = lab y := by
  have hconn : ∀ b, IsPreconnected (R.proj ⁻¹' {b}) := fun b =>
    DifferentialGeometry.Topology.isPreconnected_fibre_of_mem (p := R.proj)
      (fun y => R.isPreconnected_proj_preimage y) b
  exact DifferentialGeometry.Topology.eq_of_mem_of_isPreconnected_fibre (p := R.proj)
    hconn hsat hlab hx hxy

theorem isOpen_proj_image_label (hO : IsOpen O) (hlab : ContinuousOn lab O) (i : ι) :
    IsOpen (R.proj '' (O ∩ lab ⁻¹' {i})) := by
  exact DifferentialGeometry.Topology.isOpen_image_fibre_label
    R.isOpenMap_proj_of_submersion hO hlab i

theorem disjoint_proj_image_label (hsat : ∀ x y, R.proj x = R.proj y → x ∈ O → y ∈ O)
    (hlab : ContinuousOn lab O) {i j : ι} (hij : i ≠ j) :
    Disjoint (R.proj '' (O ∩ lab ⁻¹' {i})) (R.proj '' (O ∩ lab ⁻¹' {j})) := by
  have hconn : ∀ b, IsPreconnected (R.proj ⁻¹' {b}) := fun b =>
    DifferentialGeometry.Topology.isPreconnected_fibre_of_mem (p := R.proj)
      (fun y => R.isPreconnected_proj_preimage y) b
  exact DifferentialGeometry.Topology.disjoint_image_fibre_label (p := R.proj)
    hconn hsat hlab hij

theorem preimage_proj_image_label (hsat : ∀ x y, R.proj x = R.proj y → x ∈ O → y ∈ O)
    (hlab : ContinuousOn lab O) (i : ι) :
    R.proj ⁻¹' (R.proj '' (O ∩ lab ⁻¹' {i})) = O ∩ lab ⁻¹' {i} := by
  have hconn : ∀ b, IsPreconnected (R.proj ⁻¹' {b}) := fun b =>
    DifferentialGeometry.Topology.isPreconnected_fibre_of_mem (p := R.proj)
      (fun y => R.isPreconnected_proj_preimage y) b
  exact DifferentialGeometry.Topology.preimage_image_fibre_label (p := R.proj)
    hconn hsat hlab i

omit [TopologicalSpace ι] [DiscreteTopology ι] in
theorem iUnion_proj_image_label :
    (⋃ i, R.proj '' (O ∩ lab ⁻¹' {i})) = R.proj '' O := by
  exact DifferentialGeometry.Topology.iUnion_image_fibre_label (p := R.proj) (O := O) lab

end CircleRegion

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
