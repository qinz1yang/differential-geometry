module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimSourceBufferedChoice
public import DifferentialGeometry.Topology.Ehresmann.GraphCoordinateSubmersion
public import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

def slimF : W.pieceInterior ⊤ → BoundaryAmbient S.IntTag
    (Fin S.boundaryCollar.cusp.count) :=
  fun x => C.toChain.stageMap 2 x.1

theorem contMDiff_slimF :
    ContMDiff (𝓡 3) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      C.slimF :=
  (C.contMDiff_stageMap 2).comp (isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff

theorem mem_source_of_stageMap_mem_base (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    {p : W.Carrier} (h : C.toChain.stageMap 2 p ∈ dec.bases.base 2) :
    p ∈ dec.bases.source 2 := by
  rw [dec.bases.slim_source_eq]
  exact h

theorem stageMap_mem_base_of_mem_source (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    {p : W.Carrier} (h : p ∈ dec.bases.source 2) :
    C.toChain.stageMap 2 p ∈ dec.bases.base 2 := by
  rw [dec.bases.slim_source_eq] at h
  exact h

theorem source_two_subset_pieceInterior (dec : BoundaryDecompositionSourceBufferedFive C.toChain) :
    dec.bases.source 2 ⊆ (W.pieceInterior ⊤ : Set W.Carrier) := fun p hp =>
  ⟨trivial, mem_interior_of_distanceToBoundary_pos W g
    (lt_trans (ENNReal.ofReal_pos.2 (by norm_num)) (dec.fibres.source_buffered 2 hp))⟩

theorem isCompact_preimage_slimF (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    {Kc : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hKc : IsCompact Kc) (hKB : Kc ⊆ dec.bases.base 2) :
    IsCompact (C.slimF ⁻¹' Kc) := by
  have h1 : IsCompact (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' Kc) :=
    dec.bases.proper 2 Kc hKB hKc
  have hsub : C.toChain.stageMap 2 ⁻¹' Kc ⊆ dec.bases.source 2 := fun p hp =>
    C.mem_source_of_stageMap_mem_base dec (hKB hp)
  have h2 : Subtype.val '' (C.slimF ⁻¹' Kc : Set (W.pieceInterior ⊤)) =
      dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' Kc := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hsub hx, hx⟩
    · rintro ⟨hp, hpK⟩
      exact ⟨⟨p, C.source_two_subset_pieceInterior dec hp⟩, hpK, rfl⟩
  have hpre : (Subtype.val : W.pieceInterior ⊤ → W.Carrier) ⁻¹'
      (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' Kc) = C.slimF ⁻¹' Kc := by
    rw [← h2, Set.preimage_image_eq _ Subtype.val_injective]
  rw [← hpre]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' h1 fun p hp =>
    ⟨⟨p, C.source_two_subset_pieceInterior dec hp.1⟩, rfl⟩

theorem mfderiv_slimF_ne_zero (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    {x : W.pieceInterior ⊤} (hx : x.1 ∈ dec.bases.source 2) :
    mfderiv (𝓡 3) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      C.slimF x ≠ 0 := by
  have hloc := isLocalDiffeomorph_pieceInterior_val W ⊤
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hsurj : Surjective (mfderiv (𝓡 3) W.model
      (Subtype.val : W.pieceInterior ⊤ → W.Carrier) x) :=
    surjective_mfderiv_of_isLocalDiffeomorphAt (hloc x)
  refine mfderiv_comp_ne_zero_of_surjective (Subtype.val : W.pieceInterior ⊤ → W.Carrier)
    (C.toChain.stageMap 2) x ((C.contMDiff_stageMap 2).mdifferentiableAt hn)
    (hloc.contMDiff.mdifferentiableAt hn) hsurj ?_
  intro hmv
  have hrk := dec.bases.rank_eq 2 x.1 hx
  have h0 := finrank_range_clm_zero _ hmv
  have h1 : gafStageDim 2 = 0 := hrk.symm.trans h0
  simp [gafStageDim] at h1

include C in
theorem exists_slimSubmersion (dec : BoundaryDecompositionSourceBufferedFive C.toChain) :
    ∃ P : ProperSmoothSurfaceSubmersion (𝓡 3) (W.pieceInterior ⊤)
        (dec.bases.base 2) (dec.bases.base 2),
      ∀ x, P.toFun x = C.slimF x := by
  obtain ⟨At⟩ := dec.fibres.slimBase_graphAtlas
  choose V hVo hV using At.piece_relOpen
  have hfs := C.contMDiff_slimF
  refine ⟨{ toFun := C.slimF
            smooth := hfs
            isOpen_source := ?_
            proper := fun Kc hKc hKB => C.isCompact_preimage_slimF dec hKc hKB
            atlas := At
            region := V
            isOpen_region := hVo
            region_cover := ?_
            region_piece := ?_
            submersion := ?_ }, fun x => rfl⟩
  · have h : C.slimF ⁻¹' dec.bases.base 2 = Subtype.val ⁻¹' dec.bases.source 2 := by
      ext x
      exact ⟨C.mem_source_of_stageMap_mem_base dec, C.stageMap_mem_base_of_mem_source dec⟩
    rw [h]
    exact (dec.bases.isOpen_source 2 (by decide)).preimage continuous_subtype_val
  · intro y hy
    have hy' : y ∈ ⋃ j, At.param j '' At.dom j := by rw [← At.cover]; exact hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    exact mem_iUnion.2 ⟨j, ((Set.ext_iff.1 (hV j) y).2 hj).1⟩
  · intro j y hy
    exact (Set.ext_iff.1 (hV j) y).1 hy
  · intro j x hx
    have hxsrc : x.1 ∈ dec.bases.source 2 := C.mem_source_of_stageMap_mem_base dec hx.2
    have hxp : C.slimF x ∈ At.param j '' At.dom j := (Set.ext_iff.1 (hV j) _).1 hx
    have hopen : IsOpen {y : W.pieceInterior ⊤ |
        C.slimF y ∈ V j ∧ y.1 ∈ dec.bases.source 2} :=
      ((hVo j).preimage hfs.continuous).inter
        ((dec.bases.isOpen_source 2 (by decide)).preimage continuous_subtype_val)
    have hev : ∀ᶠ y in 𝓝 x, C.slimF y ∈ At.param j '' At.dom j := by
      filter_upwards [hopen.mem_nhds ⟨hx.1, hxsrc⟩] with y hy
      exact (Set.ext_iff.1 (hV j) _).1 ⟨hy.1, C.stageMap_mem_base_of_mem_source dec hy.2⟩
    exact surjective_mfderiv_graphCoord C.slimF hfs (At.coord j) (At.param j)
      (At.dom j) (At.isOpen_dom j) (At.param_smooth j) (At.coord_param j) hxp hev
      (C.mfderiv_slimF_ne_zero dec hxsrc)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
