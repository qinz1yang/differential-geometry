module

public import DifferentialGeometry.Analysis.LinearAlgebra.Rank
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceCoresSat
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
public import DifferentialGeometry.Topology.Connected.NoCompactClopen
public import DifferentialGeometry.Topology.RelativeInterior.RelativeInteriorRemoval

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

theorem mem_relInterior_iff {X : Type*} [TopologicalSpace X] {Y Z : Set X} {x : X} :
    x ∈ relInterior Y Z ↔ x ∈ Y ∧ ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ Y ⊆ Z :=
  mem_image_interior_preimage_val_iff

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem gafStageDim_ne_zero (st : Fin 3) : gafStageDim st ≠ 0 := by
  fin_cases st <;> simp [gafStageDim]

theorem BoundaryStageBases.continuousAt_stageMap (Bs : BoundaryStageBases C) {st : Fin 3}
    {p : W.Carrier} (hp : p ∈ Bs.source st) : ContinuousAt (C.stageMap st) p := by
  have hne : mvfderiv W.model (C.stageMap st) p ≠ 0 :=
    DifferentialGeometry.Analysis.ContinuousLinearMap.ne_zero_of_finrank_range _
      (gafStageDim_ne_zero st) (Bs.rank_eq st p hp)
  by_contra hc
  have hnd : ¬ MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (C.stageMap st) p :=
    fun h => hc h.continuousAt
  apply hne
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnd]

theorem BoundaryStageBases.continuousOn_stageMap (Bs : BoundaryStageBases C) (st : Fin 3) :
    ContinuousOn (C.stageMap st) (Bs.source st) :=
  fun _ hp => (Bs.continuousAt_stageMap hp).continuousWithinAt

theorem BoundaryInitialCoresSpec.isClosed_M₁ (ZC : BoundaryInitialCoresSpec C) :
    IsClosed ZC.M₁ :=
  isOpen_interior.isClosed_compl

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem K₃_subset_base : Kc.K₃ ⊆ Bs.base 2 :=
  iUnion_subset fun k => Kc.arc_subset_base k

theorem inter_slimBaseDomain_eq_image :
    Kc.K₃ ∩ Bs.slimBaseDomain ZC =
      C.stageMap 2 '' (ZC.M₁ ∩ (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kc.K₃)) := by
  ext y
  constructor
  · rintro ⟨hyK, p, ⟨hpM, hpX⟩, rfl⟩
    exact ⟨p, ⟨hpM, hpX, hyK⟩, rfl⟩
  · rintro ⟨p, ⟨hpM, hpX, hpK⟩, rfl⟩
    exact ⟨hpK, p, ⟨hpM, hpX⟩, rfl⟩

theorem isCompact_inter_slimBaseDomain : IsCompact (Kc.K₃ ∩ Bs.slimBaseDomain ZC) := by
  rw [Kc.inter_slimBaseDomain_eq_image]
  have hK : IsCompact (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kc.K₃) :=
    Bs.proper 2 Kc.K₃ Kc.K₃_subset_base Kc.isCompact_K₃
  exact (hK.inter_left ZC.isClosed_M₁).image_of_continuousOn
    ((Bs.continuousOn_stageMap 2).mono fun _ hp => hp.2.1)

theorem isCompact_piece : IsCompact Kc.piece :=
  Bs.proper 2 _ (inter_subset_left.trans Kc.K₃_subset_base)
    Kc.isCompact_inter_slimBaseDomain

theorem isClosed_piece : IsClosed Kc.piece :=
  Kc.isCompact_piece.isClosed

theorem isClosed_M₂ : IsClosed Kc.M₂ :=
  (isCompact_relative_interior_removal (ZC.union ∪ C.cuspCores) Kc.piece).isClosed

theorem isCompact_M₂ : IsCompact Kc.M₂ :=
  isCompact_relative_interior_removal (ZC.union ∪ C.cuspCores) Kc.piece

theorem relInterior_subset_piece : relInterior ZC.M₁ Kc.piece ⊆ Kc.piece := by
  intro x hx
  obtain ⟨hxM, O, -, hxO, hOS⟩ := mem_relInterior_iff.mp hx
  exact hOS ⟨hxO, hxM⟩

theorem M₂_subset_M₁ : Kc.M₂ ⊆ ZC.M₁ :=
  sdiff_subset

theorem piece_inter_frontier_subset :
    Kc.piece ∩ frontier ZC.M₁ ⊆ relInterior ZC.M₁ Kc.piece := by
  rintro x ⟨hxS, hxf⟩
  have hxX : x ∈ Bs.source 2 := hxS.1
  have hy : C.stageMap 2 x ∈ relInterior (Bs.base 2) Kc.K₃ :=
    Kc.faces_subset ⟨x, ⟨hxf, hxX⟩, rfl⟩
  obtain ⟨-, O, hO, hyO, hOK⟩ := mem_relInterior_iff.mp hy
  have hnhds : Bs.source 2 ∩ C.stageMap 2 ⁻¹' O ∈ 𝓝 x :=
    inter_mem ((Bs.isOpen_source 2 (by decide)).mem_nhds hxX)
      ((Bs.continuousAt_stageMap hxX).preimage_mem_nhds (hO.mem_nhds hyO))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hnhds
  have hxM : x ∈ ZC.M₁ := ZC.isClosed_M₁.frontier_subset hxf
  refine mem_relInterior_iff.mpr ⟨hxM, U, hU, hxU, ?_⟩
  rintro z ⟨hzU, hzM⟩
  have hzX : z ∈ Bs.source 2 := (hUsub hzU).1
  have hzB : C.stageMap 2 z ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hzX
  exact ⟨hzX, hOK ⟨(hUsub hzU).2, hzB⟩, z, ⟨hzM, hzX⟩, rfl⟩

theorem piece_inter_M₂_subset :
    Kc.piece ∩ Kc.M₂ ⊆ frontier Kc.piece \ frontier ZC.M₁ := by
  rintro x ⟨hxS, hxM, hxrel⟩
  refine ⟨?_, fun hxf => hxrel (Kc.piece_inter_frontier_subset ⟨hxS, hxf⟩)⟩
  rw [Kc.isClosed_piece.frontier_eq]
  exact ⟨hxS, fun hint => hxrel (mem_relInterior_iff.mpr
    ⟨hxM, interior Kc.piece, isOpen_interior, hint, fun _ hy => interior_subset hy.1⟩)⟩

theorem frontier_M₁_diff_subset : frontier ZC.M₁ \ Kc.piece ⊆ frontier Kc.M₂ := by
  rintro x ⟨hxf, hxS⟩
  rw [ZC.isClosed_M₁.frontier_eq] at hxf
  rw [Kc.isClosed_M₂.frontier_eq]
  exact ⟨⟨hxf.1, fun hrel => hxS (Kc.relInterior_subset_piece hrel)⟩,
    fun hint => hxf.2 (interior_mono Kc.M₂_subset_M₁ hint)⟩

theorem frontier_M₂_subset :
    frontier Kc.M₂ ⊆ (frontier ZC.M₁ \ Kc.piece) ∪ (frontier Kc.piece \ frontier ZC.M₁) := by
  intro x hx
  rw [Kc.isClosed_M₂.frontier_eq] at hx
  obtain ⟨hxM₂, hxint⟩ := hx
  by_cases hxf₁ : x ∈ frontier ZC.M₁
  · exact Or.inl ⟨hxf₁, fun hxS => hxM₂.2 (Kc.piece_inter_frontier_subset ⟨hxS, hxf₁⟩)⟩
  · have hxint₁ : x ∈ interior ZC.M₁ := by
      by_contra h
      rw [ZC.isClosed_M₁.frontier_eq] at hxf₁
      exact hxf₁ ⟨hxM₂.1, h⟩
    by_cases hxS : x ∈ Kc.piece
    · exact Or.inr (Kc.piece_inter_M₂_subset ⟨hxS, hxM₂⟩)
    · exfalso
      apply hxint
      rw [mem_interior]
      refine ⟨interior ZC.M₁ ∩ Kc.pieceᶜ, fun y hy => ⟨interior_subset hy.1, fun hyrel =>
        hy.2 (Kc.relInterior_subset_piece hyrel)⟩,
        isOpen_interior.inter Kc.isClosed_piece.isOpen_compl, hxint₁, hxS⟩

theorem disjoint_faces :
    Disjoint (frontier ZC.M₁ \ Kc.piece) (frontier Kc.piece \ frontier ZC.M₁) :=
  Set.disjoint_left.mpr fun _ hx hx' => hx'.2 hx.1

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse

section CompactSlimBundleBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem piece_eq_iUnion_fibre :
    Kc.piece = ⋃ y ∈ Kc.K₃ ∩ Bs.slimBaseDomain ZC, Bs.fibre 2 y := by
  ext p
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hpX, hpy⟩
    exact ⟨_, hpy, hpX, rfl⟩
  · rintro ⟨y, hy, hpX, hpy⟩
    have hpy' : C.stageMap 2 p = y := mem_singleton_iff.mp hpy
    exact ⟨hpX, show C.stageMap 2 p ∈ _ by rw [hpy']; exact hy⟩

theorem fibre_subset_piece {y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hy : y ∈ Kc.K₃ ∩ Bs.slimBaseDomain ZC) : Bs.fibre 2 y ⊆ Kc.piece := by
  rw [Kc.piece_eq_iUnion_fibre]
  exact subset_biUnion_of_mem (u := fun y => Bs.fibre 2 y) hy

theorem stageMap_image_piece :
    C.stageMap 2 '' Kc.piece = Kc.K₃ ∩ Bs.slimBaseDomain ZC := by
  refine Subset.antisymm (image_subset_iff.mpr fun p hp => hp.2) fun y hy => ?_
  obtain ⟨p, ⟨-, hpX⟩, rfl⟩ := hy.2
  exact ⟨p, ⟨hpX, hy⟩, rfl⟩

theorem isCompact_piece_inter_preimage
    {L : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hL : L ⊆ Kc.K₃ ∩ Bs.slimBaseDomain ZC) (hLc : IsCompact L) :
    IsCompact (Kc.piece ∩ C.stageMap 2 ⁻¹' L) := by
  have h : Kc.piece ∩ C.stageMap 2 ⁻¹' L = Bs.source 2 ∩ C.stageMap 2 ⁻¹' L := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1, hp.2⟩, fun hp => ⟨⟨hp.1, hL hp.2⟩, hp.2⟩⟩
  rw [h]
  exact Bs.proper 2 L (hL.trans (inter_subset_left.trans Kc.K₃_subset_base)) hLc

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
end CompactSlimBundleBody

section CompactSlimFacesSaturationBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : BoundaryStageBases C}

namespace BoundaryCompactSlimChoice

variable {Z : BoundaryInitialCoresSpecSat C Bs}
  (Kc : BoundaryCompactSlimChoice Bs Z.toBoundaryInitialCoresSpec)

theorem piece_subset_M₁ : Kc.piece ⊆ Z.M₁ := by
  rintro x ⟨hxX, -, p, ⟨hpM, hpX⟩, hpx⟩
  exact Z.mem_M₁_of_stageMap_eq (st := 2) (by decide) hpM hpX hxX hpx.symm

theorem frontier_piece_diff_subset :
    frontier Kc.piece \ frontier Z.M₁ ⊆ Kc.piece ∩ Kc.M₂ := by
  rintro x ⟨hxf, hxf₁⟩
  rw [Kc.isClosed_piece.frontier_eq] at hxf
  have hxM₁ : x ∈ Z.M₁ := Kc.piece_subset_M₁ hxf.1
  have hxint₁ : x ∈ interior Z.M₁ := by
    by_contra h
    rw [Z.isClosed_M₁.frontier_eq] at hxf₁
    exact hxf₁ ⟨hxM₁, h⟩
  refine ⟨hxf.1, hxM₁, fun hxrel => ?_⟩
  obtain ⟨-, O, hO, hxO, hOS⟩ := mem_relInterior_iff.mp hxrel
  apply hxf.2
  rw [mem_interior]
  exact ⟨O ∩ interior Z.M₁, fun y hy => hOS ⟨hy.1, interior_subset hy.2⟩,
    hO.inter isOpen_interior, hxO, hxint₁⟩

theorem piece_inter_M₂_eq : Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier Z.M₁ :=
  Subset.antisymm Kc.piece_inter_M₂_subset Kc.frontier_piece_diff_subset

theorem disjoint_interior_union_piece :
    Disjoint (interior (Z.union ∪ C.cuspCores)) (interior Kc.piece) :=
  Set.disjoint_left.mpr fun _ hx hxS => Kc.piece_subset_M₁ (interior_subset hxS) hx

end BoundaryCompactSlimChoice

namespace BoundaryCompactSlimChoice

variable {ZC : BoundaryInitialCoresSpec C} (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem disjoint_interior_piece_M₂ : Disjoint (interior Kc.piece) (interior Kc.M₂) := by
  refine Set.disjoint_left.mpr fun x hxS hxM₂ => (interior_subset hxM₂).2 ?_
  exact mem_relInterior_iff.mpr ⟨(interior_subset hxM₂).1, interior Kc.piece,
    isOpen_interior, hxS, fun _ hy => interior_subset hy.1⟩

theorem disjoint_interior_union_M₂ :
    Disjoint (interior (ZC.union ∪ C.cuspCores)) (interior Kc.M₂) :=
  Set.disjoint_left.mpr fun _ hx hxM₂ => (interior_subset hxM₂).1 hx

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
end CompactSlimFacesSaturationBody

section NoClosedBaseComponentBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem BoundaryStageBases.source_ne_univ (Bs : BoundaryStageBases C)
    (WF : BoundaryWholeFiberSpec C Bs) (st : Fin 3) : Bs.source st ≠ univ := by
  intro h
  obtain ⟨x, hx⟩ := (B.connected ⟨0, B.count_pos⟩).nonempty
  have hxb : x ∈ W.model.boundary W.Carrier := B.covers ▸ mem_iUnion.mpr ⟨_, hx⟩
  have hlt := WF.source_buffered st (h ▸ mem_univ x)
  have hle : distanceToBoundary W g x ≤ 0 := by
    unfold distanceToBoundary
    calc (⨅ q : W.model.boundary W.Carrier, riemannianEDistOf g x q) ≤
          riemannianEDistOf g x (⟨x, hxb⟩ : W.model.boundary W.Carrier) := iInf_le _ _
      _ = 0 := riemannianEDistOf_self _ _
  exact absurd (hlt.trans_le hle) (by simp)

theorem BoundaryStageBases.no_closed_base_component (Bs : BoundaryStageBases C)
    (WF : BoundaryWholeFiberSpec C Bs) {st : Fin 3} (hst : st ≠ 1)
    {Γ : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))} (hΓB : Γ ⊆ Bs.base st)
    (hΓc : IsCompact Γ) (hΓo : ∃ O, IsOpen O ∧ O ∩ Bs.base st = Γ) : Γ = ∅ := by
  have hmaps : MapsTo (C.stageMap st) (Bs.source st) (Bs.base st) :=
    fun p hp => Bs.image_eq st ▸ mem_image_of_mem _ hp
  have h0 := eq_empty_inter_preimage_of_isCompact_relativelyOpen (C.stageMap st)
    (Bs.source st) (Bs.base st)
    (Bs.isOpen_source st hst) (Bs.source_ne_univ WF st) (Bs.continuousOn_stageMap st)
    hmaps (Bs.proper st) hΓB hΓc hΓo
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ : y ∈ C.stageMap st '' Bs.source st := (Bs.image_eq st).symm ▸ hΓB hy
  exact (eq_empty_iff_forall_notMem.mp h0) p ⟨hp, hy⟩

end DifferentialGeometry.Geometry.Collapse
end NoClosedBaseComponentBody
