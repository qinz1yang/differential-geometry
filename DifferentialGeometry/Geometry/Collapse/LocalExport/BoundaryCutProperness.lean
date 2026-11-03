module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition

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

open Set Function Metric Topology

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

omit [ConnectedSpace W.Carrier] in
theorem image_restrictProj {k : ℕ} {Q : SmoothSubmersion W k} {Bs : Type*} [TopologicalSpace Bs]
    {q : W.Carrier → Bs} {ι : Q.Base → Bs} {src : Set W.Carrier}
    (h : StageIdentSrc Q q ι src) (V : TopologicalSpace.Opens Q.Base) (K : Set V) :
    Subtype.val '' (Q.restrictProj V ⁻¹' K) = src ∩ q ⁻¹' (ι '' (Subtype.val '' K)) := by
  rw [← stageSetSrc h]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyp, hyV⟩ := Q.exists_of_mem_restrictParent y.2
    refine ⟨hyp, ?_⟩
    exact ⟨_, hy, rfl⟩
  · rintro ⟨hx, k, hk, hkx⟩
    refine ⟨⟨x, Q.mem_restrictParent_of hx (hkx ▸ k.2)⟩, ?_, rfl⟩
    have : Q.restrictProj V ⟨x, Q.mem_restrictParent_of hx (hkx ▸ k.2)⟩ = k :=
      Subtype.ext hkx.symm
    rw [mem_preimage, this]
    exact hk

section Proper

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
  {dec : BoundaryDecompositionSourceBufferedFive C} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

theorem BoundaryStageGeometryOfBufferedDecomposition.circle_proper :
    ∀ K : Set P.cut.circleBaseOpen, IsCompact K →
      IsCompact (Subtype.val ''
          (P.stageGeometry.circle.restrictProj P.cut.circleBaseOpen ⁻¹' K)) := by
  intro K hK
  rw [image_restrictProj P.circle_ident]
  have h1 : IsCompact (P.ιcircle '' (Subtype.val '' K)) :=
    (hK.image continuous_subtype_val).image P.circle_ident.emb.continuous
  have h2 : P.ιcircle '' (Subtype.val '' K) ⊆ dec.bases.base 0 := by
    rintro _ ⟨z, -, rfl⟩
    exact P.circle_range ⟨z, rfl⟩
  exact dec.bases.proper 0 _ h2 h1

theorem BoundaryStageGeometryOfBufferedDecomposition.edge_proper :
    ∀ K : Set P.cut.edgeBaseOpen, IsCompact K →
      IsCompact (Subtype.val '' {x : P.cut.edgeSource |
        P.stageGeometry.edge.restrictProj P.cut.edgeBaseOpen x ∈ K ∧
          P.cut.edgeHeight x ≤ P.stageGeometry.edge.level}) := by
  intro K hK
  have h1 : IsCompact (P.ιedge '' (Subtype.val '' K)) :=
    (hK.image continuous_subtype_val).image P.edge_ident.emb.continuous
  have h2 : P.ιedge '' (Subtype.val '' K) ⊆ dec.bases.base 1 := by
    rintro _ ⟨z, -, rfl⟩
    exact P.edge_range ⟨z, rfl⟩
  have hc := dec.bases.proper 1 _ h2 h1
  have hcut : dec.bases.source 1 = dec.bases.parent.edgeParent ∩
      {p | C.heightRatio p ≤ 4 * Δ} := dec.bases.parent.edgeParent_cut
  convert hc using 1
  ext x
  constructor
  · rintro ⟨y, ⟨hyK, hyh⟩, rfl⟩
    have hy : y.1 ∈ Subtype.val '' (P.stageGeometry.edge.restrictProj P.cut.edgeBaseOpen ⁻¹' K) :=
      ⟨y, hyK, rfl⟩
    rw [image_restrictProj P.edge_ident] at hy
    refine ⟨?_, hy.2⟩
    rw [hcut]
    refine ⟨hy.1, ?_⟩
    have h3 : P.cut.edgeHeight y = C.heightRatio y.1 := P.edge_height _
    have h4 : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
    change C.heightRatio y.1 ≤ 4 * Δ
    rw [← h3, ← h4]
    exact hyh
  · rintro ⟨hx1, hf⟩
    rw [hcut] at hx1
    have hx : x ∈ dec.bases.parent.edgeParent ∩
        C.stageMap 1 ⁻¹' (P.ιedge '' (Subtype.val '' K)) := ⟨hx1.1, hf⟩
    rw [← image_restrictProj P.edge_ident] at hx
    obtain ⟨y, hyK, rfl⟩ := hx
    refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
    have h3 : P.cut.edgeHeight y = C.heightRatio y.1 := P.edge_height _
    have h4 : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
    rw [h3, h4]
    exact hx1.2

end Proper

section Compact

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}

include C in
theorem circle_cbase_compact (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec) :
    IsCompact (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen) := by
  have h1 : IsCompact P.cut.C₁ := by
    refine P.circle_ident.emb.isInducing.isCompact_iff.2 ?_
    rw [P.cut_C₁]
    exact geom.pieces.2.1.image (C.contMDiff_stageMap 0).continuous
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe_subtype]; exact P.cut.C₁_sub)]
  exact h1

include C in
theorem edge_cbase_compact (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec) :
    IsCompact (Subtype.val ⁻¹' P.cut.C₂ : Set P.cut.edgeBaseOpen) := by
  have h1 : IsCompact P.cut.C₂ := by
    refine P.edge_ident.emb.isInducing.isCompact_iff.2 ?_
    rw [P.cut_C₂]
    exact geom.pieces.1.image (C.contMDiff_stageMap 1).continuous
  refine Topology.IsEmbedding.subtypeVal.isCompact_iff.2 ?_
  rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe_subtype]; exact P.cut.C₂_sub)]
  exact h1

end BoundaryStageChainWithBounds

end Compact

end DifferentialGeometry.Geometry.Collapse
