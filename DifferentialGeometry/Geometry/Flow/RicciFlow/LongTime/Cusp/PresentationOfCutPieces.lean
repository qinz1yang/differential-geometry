module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PresentationOfCutCast
public import DifferentialGeometry.Topology.Connected.FinitePartition
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem isOpen_coreInteriorImage (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : IsOpen (coreInteriorImage L j hj i) := by
  have hemb := L.cores.embedding i (slices j).time (L.time_late j hj)
  have hopen : IsOpen (Set.range (fun x : ↥(L.cores.domain i (slices j).time) =>
      L.cores.map i (slices j).time (L.time_late j hj) x)) :=
    Manifold.isOpen_range_of_isSmoothEmbedding (by simp) hemb
  have hoe : _root_.Topology.IsOpenEmbedding (fun x : ↥(L.cores.domain i (slices j).time) =>
      L.cores.map i (slices j).time (L.time_late j hj) x) := ⟨hemb.isEmbedding, hopen⟩
  have hV : IsOpen {x : ↥(L.cores.domain i (slices j).time) |
      x.val ∈ (L.truncation j i).inclusion '' ((L.truncation j i).core.interior : Set _)} :=
    (L.truncation j i).interior_image.preimage continuous_subtype_val
  have := hoe.isOpenMap _ hV
  convert this using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hz
    exact ⟨⟨_, inclusion_mem_domain L j hj i c⟩, ⟨c, hc, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨c, hc, hcx⟩, rfl⟩
    exact ⟨x.val, ⟨c, hc, hcx⟩, rfl⟩

theorem coreInteriorImage_disjoint (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j) :
    Pairwise fun i i' => Disjoint (coreInteriorImage L j hj i) (coreInteriorImage L j hj i') := by
  intro i i' hne
  refine (L.cores.disjoint (slices j).time (L.time_late j hj) hne).mono ?_ ?_
  · rintro _ ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i c, rfl⟩
  · rintro _ ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i' c, rfl⟩

theorem range_coreMap_disjoint (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    {i i' : Fin L.cores.count} (hne : i ≠ i') :
    Disjoint (Set.range (coreMap L j hj i)) (Set.range (coreMap L j hj i')) := by
  refine (L.cores.disjoint (slices j).time (L.time_late j hj) hne).mono ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i c, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i' c, rfl⟩

theorem isClosed_range_coreMap (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : IsClosed (Set.range (coreMap L j hj i)) :=
  (isCompact_range (coreMap L j hj i).continuous).isClosed

theorem coreInteriorImage_subset_range (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : coreInteriorImage L j hj i ⊆ Set.range (coreMap L j hj i) := by
  rintro _ ⟨y, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨c, rfl⟩

theorem range_diff_subset_ports (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) :
    Set.range (coreMap L j hj i) \ coreInteriorImage L j hj i ⊆
      ⋃ q : Fin (L.truncation j i).count, Set.range (portPoint L j hj i q) := by
  rintro _ ⟨⟨c, rfl⟩, hn⟩
  have hb : c ∈ (L.truncation j i).core.model.boundary (L.truncation j i).core.Carrier := by
    by_contra hb'
    have hi : (L.truncation j i).core.model.IsInteriorPoint c :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint c).mpr hb'
    exact hn ⟨_, ⟨c, hi, rfl⟩, rfl⟩
  rw [(L.truncation j i).boundary_exhausted] at hb
  obtain ⟨q, y, rfl⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨q, y, (coreMap_boundary L j hj i q y).symm⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

def slicePhi (s : RegularSlice F.observation) :
    (postStage F.observation s.time).Carrier ≃ₜ s.stage.Carrier :=
  (exists_slicePhi s).choose

theorem slicePhi_spec (s : RegularSlice F.observation)
    (S : Set (postStage F.observation s.time).Carrier) (T : Set s.stage.Carrier) (h : HEq S T) :
    slicePhi s '' S = T :=
  (exists_slicePhi s).choose_spec S T h

theorem continuous_val (s : RegularSlice F.observation) (C : ConnectedComponents s.stage.Carrier) :
    Continuous (Subtype.val : (s.stage.toClosedOrientedManifold.component C).Carrier → s.stage.Carrier) :=
  continuous_subtype_val

def psi (L : LateCutFamily F K slices) (j : ℕ) (C : ConnectedComponents (slices j).stage.Carrier) :
    C((L.decomposition j C).carrier.Carrier, (postStage F.observation (slices j).time).Carrier) :=
  ⟨fun x => (slicePhi (slices j)).symm
      (((L.decomposition j C).reconstructionHomeomorph ((L.decomposition j C).boundary.quotientMap x)).val),
    (slicePhi (slices j)).symm.continuous.comp ((continuous_val (slices j) C).comp
      ((L.decomposition j C).reconstructionHomeomorph.continuous.comp
        (L.decomposition j C).boundary.quotientMap.continuous))⟩

theorem psi_not_port (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier)
    {x : (L.decomposition j C).carrier.Carrier}
    (hx : (L.decomposition j C).carrier.model.IsInteriorPoint x)
    (p : Σ i : Fin L.cores.count, Fin (L.truncation j i).count) (y : Torus) :
    psi L j C x ≠ portPoint L j hj p.1 p.2 y := by
  obtain ⟨⟨C', s'⟩, rfl⟩ := (L.port j hj).surjective p
  intro heq
  obtain ⟨e, he⟩ := exists_seam_reparam L j hj C' s' (slicePhi (slices j))
    (slicePhi_spec (slices j))
  have h1 : (((L.decomposition j C).reconstructionHomeomorph
      ((L.decomposition j C).boundary.quotientMap x)).val) =
      ((L.decomposition j C').reconstructionAtlas.torusInPrime
        (L.decomposition j C').reconstruction s' (e.symm y)).val := by
    have := congrArg (slicePhi (slices j)) heq
    rw [he (e.symm y)] at *
    simpa [psi] using this
  have hCC : C = C' := by
    have p1 : ConnectedComponents.mk (((L.decomposition j C).reconstructionHomeomorph
      ((L.decomposition j C).boundary.quotientMap x)).val) = C :=
      ((L.decomposition j C).reconstructionHomeomorph
        ((L.decomposition j C).boundary.quotientMap x)).property
    have p2 : ConnectedComponents.mk (((L.decomposition j C').reconstructionAtlas.torusInPrime
        (L.decomposition j C').reconstruction s' (e.symm y)).val) = C' :=
      ((L.decomposition j C').reconstructionAtlas.torusInPrime
        (L.decomposition j C').reconstruction s' (e.symm y)).property
    rw [← p1, ← p2, h1]
  subst hCC
  have h2 : (L.decomposition j C).reconstructionHomeomorph
      ((L.decomposition j C).boundary.quotientMap x) =
      (L.decomposition j C).reconstructionHomeomorph
        ((L.decomposition j C).boundary.quotientMap
          ((L.decomposition j C).boundary.leftParam s' (e.symm y)).val) :=
    Subtype.ext h1
  have h3 := (L.decomposition j C).reconstructionHomeomorph.injective h2
  have h4 := (L.decomposition j C).boundary.interior_fiber_singleton hx h3
  have hb : x ∈ (L.decomposition j C).carrier.model.boundary (L.decomposition j C).carrier.Carrier := by
    rw [h4, (L.decomposition j C).boundary.boundary_exhausted]
    exact Set.mem_iUnion.mpr ⟨s', Or.inl ((L.decomposition j C).boundary.leftParam s' (e.symm y)).property⟩
  exact ((L.decomposition j C).carrier.model.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hb

theorem piece_subset_closure_interior {C0 : CompactCarrier.{u}} (D : C0.Components)
    (p : Fin D.count) :
    (D.piece p : Set C0.Carrier) ⊆ closure (C0.pieceInterior (D.piece p) : Set C0.Carrier) := by
  intro x hx
  rw [mem_closure_iff]
  intro o ho hxo
  have hd : Dense (C0.model.interior C0.Carrier) := ModelWithCorners.dense_interior C0.model
  obtain ⟨z, ⟨hzo, hzp⟩, hzi⟩ := hd.inter_open_nonempty (o ∩ (D.piece p : Set C0.Carrier))
    (ho.inter (D.piece p).isOpen) ⟨x, hxo, hx⟩
  exact ⟨z, hzo, hzp, hzi⟩

theorem piece_dichotomy (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (C : ConnectedComponents (slices j).stage.Carrier)
    (p : Fin (L.decomposition j C).components.count) :
    (∃ i0, ∀ x ∈ ((L.decomposition j C).components.piece p : Set (L.decomposition j C).carrier.Carrier),
        psi L j C x ∈ Set.range (coreMap L j hj i0)) ∨
    (∀ x ∈ ((L.decomposition j C).components.piece p : Set (L.decomposition j C).carrier.Carrier),
        psi L j C x ∈ exteriorRegion L j hj) := by
  let D := L.decomposition j C
  let Sint : Set D.carrier.Carrier := (D.carrier.pieceInterior (D.components.piece p) : Set _)
  have hconn : IsConnected Sint := isConnected_iff_connectedSpace.mpr (D.components.interior_connected p)
  have hXc : IsConnected (psi L j C '' Sint) := hconn.image _ (psi L j C).continuous.continuousOn
  have hcl : ∀ x ∈ (D.components.piece p : Set D.carrier.Carrier),
      psi L j C x ∈ closure (psi L j C '' Sint) := fun x hx =>
    image_closure_subset_closure_image (psi L j C).continuous
      ⟨x, piece_subset_closure_interior D.components p hx, rfl⟩
  have hB : ∀ i, Disjoint (psi L j C '' Sint)
      (Set.range (coreMap L j hj i) \ coreInteriorImage L j hj i) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    obtain ⟨q, z, hz⟩ := Set.mem_iUnion.mp (range_diff_subset_ports L j hj i hy)
    exact psi_not_port L j hj C hx.2 ⟨i, q⟩ z hz.symm
  rcases IsPreconnected.subset_piece_or_subset_compl_iUnion
    (fun i => coreInteriorImage L j hj i)
    (fun i => Set.range (coreMap L j hj i)) (isOpen_coreInteriorImage L j hj)
    (coreInteriorImage_disjoint L j hj) (isClosed_range_coreMap L j hj)
    (coreInteriorImage_subset_range L j hj) _ hXc.isPreconnected hXc.nonempty hB with
    ⟨i0, hi0⟩ | hV
  · left
    refine ⟨i0, fun x hx => ?_⟩
    exact (isClosed_range_coreMap L j hj i0).closure_subset_iff.mpr
      (fun y hy => coreInteriorImage_subset_range L j hj i0 (hi0 hy)) (hcl x hx)
  · right
    intro x hx
    have hEc : IsClosed (exteriorRegion L j hj) :=
      (isOpen_iUnion (isOpen_coreInteriorImage L j hj)).isClosed_compl
    refine hEc.closure_subset_iff.mpr (fun y hy => ?_) (hcl x hx)
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact (hV hy) (Set.mem_iUnion.mpr ⟨i, coreInteriorImage_subset_range L j hj i hi⟩)

end DifferentialGeometry.RicciFlow.LongTime
