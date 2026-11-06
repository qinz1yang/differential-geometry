module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainsExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreProductEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDiskRimFibreWholeFiber
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgePieceCompact
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryToriOfEmbeddings

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

theorem CompactSlimChoice.pieces_partial
    {C₀ : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ}
    {Bs : Bases C₀} (Kc : CompactSlimChoice Bs)
    (hPe : IsCompact Kc.edgePiece) :
    IsCompact Kc.edgePiece ∧ IsCompact Kc.remainder ∧ Kc.M₂ = Kc.edgePiece ∪ Kc.remainder := by
  refine ⟨hPe, (isClosed_sdiff_relInterior Kc.isClosed_M₂ Kc.edgePiece).isCompact, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hP : x ∈ Kc.edgePiece
    · exact Or.inl hP
    · exact Or.inr ⟨hx, fun h => hP (DifferentialGeometry.Geometry.Collapse.relInterior_subset_right Kc.M₂ Kc.edgePiece h)⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspCollar_of_product {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.boundaryCollar.cusp.count, ∃ U : Set W.Carrier, IsOpen U ∧
      S.boundaryCollar.cusp.component i ⊆ U ∧ U ⊆ C.toChain.cuspCore i ∧
      Disjoint (closure U) (C.toChain.cuspFront i) := by
  intro i
  obtain ⟨Φ, hΦ, hrange, h0, h1⟩ :=
    C.product_embedding_on_chain hrd hrd4 hrdc hprem hθ i
  have hbd : ∀ t, W.model.IsBoundaryPoint (Φ (t, iccEnd false)) := by
    intro t
    have hmem : Φ (t, iccEnd false) ∈ S.boundaryCollar.cusp.component i := by
      rw [← h0]
      exact ⟨t, rfl⟩
    have hb : Φ (t, iccEnd false) ∈ W.model.boundary W.Carrier := by
      rw [← S.boundaryCollar.cusp.covers]
      exact mem_iUnion.mpr ⟨i, hmem⟩
    exact hb
  obtain ⟨d, -, hdt, -⟩ := HalfCollar.halfCollar_of_boundary_embedding W Φ hΦ hbd
  refine ⟨Φ '' {p | (p.2 : ℝ) < 1 / 2}, hdt ▸ d.open_target, ?_, ?_, ?_⟩
  · rw [← h0]
    rintro _ ⟨t, rfl⟩
    refine ⟨(t, iccEnd false), ?_, rfl⟩
    change ((iccEnd false : Icc (0 : ℝ) 1) : ℝ) < 1 / 2
    simp [iccEnd]
  · rw [← hrange]
    exact image_subset_range _ _
  · rw [← h1]
    exact HalfCollar.closure_halfCollar_disjoint Φ hΦ.contMDiff.continuous
      hΦ.isEmbedding.injective

theorem cuspFace {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (hPe : IsClosed Kc.edgePiece)
    (hdisk : ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ Bs.source 2 = ∅ →
      Disjoint (C.toChain.cuspFront i) Kc.edgePiece) :
    ∀ i : Fin S.boundaryCollar.cusp.count,
      (∃ y ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y ∧
        C.toChain.cuspFront i ⊆ Kc.piece) ∨
      (∃ x ∈ Kc.remainder, C.toChain.cuspFront i =
          connectedComponentIn (frontier Kc.remainder) x ∧
        Disjoint (C.toChain.cuspFront i) Kc.edgePiece) := by
  intro i
  by_cases h : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty
  · left
    obtain ⟨y, hyB, hfib⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i h
    refine ⟨y, hyB, hfib, ?_⟩
    obtain ⟨p, hp, hpX⟩ := h
    have hF := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
    have hHf : C.toChain.cuspFront i ⊆ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := fun x hx =>
      hF ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
    have hpy : C.toChain.stageMap 2 p = y := by
      have hp' : p ∈ Bs.fibre 2 y := hfib ▸ hp
      exact hp'.2
    have hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := C.toChain.isClosed_M₁.frontier_subset (hHf hp)
    have hyK : y ∈ Kc.K₃ := by
      have h := Kc.slimCut.faces_subset ⟨p, ⟨hHf hp, hpX⟩, hpy⟩
      obtain ⟨-, O, -, hyO, hOK⟩ := mem_relInterior_iff.mp h
      exact hOK ⟨hyO, (Bs.image_eq 2 ▸ ⟨p, hpX, hpy⟩ : y ∈ Bs.base 2)⟩
    have hyD : y ∈ Bs.slimBaseDomain := ⟨p, ⟨hpM, hpX⟩, hpy⟩
    intro q hq
    have hq' : q ∈ Bs.fibre 2 y := hfib ▸ hq
    exact ⟨hq'.1, by rw [mem_preimage, hq'.2]; exact ⟨hyK, hyD⟩⟩
  · right
    have hi : C.toChain.cuspFront i ∩ Bs.source 2 = ∅ := not_nonempty_iff_eq_empty.mp h
    obtain ⟨p, hp⟩ := (C.isConnected_cuspFront hrd hrd4 hrdc hprem hθ i).nonempty
    obtain ⟨hpR, hcomp, hd⟩ := C.cuspFront_component_frontier_remainder Z hrd hrd4 hrdc hprem
      hθ Kc hPe i hi (hdisk i hi) hp
    exact ⟨p, hpR, hcomp, hd⟩

theorem boundaryGeometricExportsWithSmoothFibres_of_rows
    (dec : BoundaryDecompositionSourceBufferedFive C.toChain) (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (hΔ : 2 ≤ Δ)
    (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000)
    (h3βc : 3 * βc ≤ β 2) (hγ : 0 ≤ γ) (hγ34 : γ ≤ 3 / 4)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hG4s : ∀ ℓ, ∀ y ∈ dec.bases.base 1, dec.edge.faceFun ℓ y = 0 →
      ∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y ∈ O ∧ ContDiffOn ℝ ∞ (dec.edge.faceFun ℓ) O)
    (hG6 : dec.slim.remainder ⊆ dec.bases.source 0 ∧
      dec.slim.edgePiece ∩ dec.slim.remainder = dec.slim.verticalFace ∧
      dec.slim.remainder ∩ frontier dec.slim.M₂ =
        frontier dec.slim.M₂ \ relInterior (frontier dec.slim.M₂) dec.slim.horizontalFace ∧
      dec.slim.remainder =
        dec.bases.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' dec.slim.remainder) ∧
      ∀ p ∈ dec.slim.verticalFace ∩ dec.slim.horizontalFace,
        ∃! ℓ, dec.edge.faceFun ℓ (C.toChain.stageMap 1 p) = 0)
    (hG6c : CircleBaseCornerCharts dec.slim)
    (hG7 : ∀ x ∈ frontier dec.slim.M₂, ∃ P : Surface.EmbeddedFacePartition
        (connectedComponentIn (frontier dec.slim.M₂) x),
      (∀ i, ∃ y ∈ C.toChain.stageMap 1 '' dec.slim.horizontalFace,
        Subtype.val '' P.disk i =
          connectedComponentIn (frontier dec.slim.M₂) x ∩ dec.bases.fibre 1 y) ∧
      Subtype.val '' (⋃ j, P.piece j) =
        connectedComponentIn (frontier dec.slim.M₂) x ∩ dec.slim.remainder)
    (hdisk : ∀ i : Fin S.boundaryCollar.cusp.count, C.toChain.cuspFront i ∩ dec.bases.source 2 = ∅ →
      Disjoint (C.toChain.cuspFront i) dec.slim.edgePiece) :
    BoundaryGeometricExportsSourceBufferedFive C.toChain dec := by
  have hPe := dec.slim.isCompact_edgePiece dec.zero hΔ hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2
    hσL hbη h3b hbH hLΛ hμΔ
  obtain ⟨hP1, hP2, hP3⟩ := dec.slim.pieces_partial hPe
  obtain ⟨hF3, hF4, hF5⟩ := slimCut_faces dec.zero dec.slim.slimCut
  exact
    { edgeFacesSmooth := hG4s
      zeroSlim := C.zeroFace_eq_slimFibre_direct dec.fibres hεr
      cusp := C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ
      cuspProduct := C.product_embedding_on_chain hrd hrd4 hrdc hprem hθ
      cuspCollar := C.cuspCollar_of_product hrd hrd4 hrdc hprem hθ
      diskRim := C.wholeDiskBoundary_eq_wholeCircleFiber h3βc (by linarith only [hβ2]) hγ hγ34
        C.validity.c_two_lt_one_hundred_thousandth hC dec.fibres
      buffer := C.toChain.M₁_subset_buffer _
      frontierM₁ := C.frontier_M₁ dec.zero hrd hrd4 hrdc hprem hθ
      frontSlim := C.cuspFront_eq_fibre_of_nonempty_inter_source dec.fibres hrd hrd4 hrdc hprem hθ
      faces := ⟨hF3, hF4, hF5⟩
      pieces := ⟨hP1, hP2, hP3, hG6⟩
      circleCorners := hG6c
      partition := hG7
      cuspFace := C.cuspFace dec.fibres dec.zero hrd hrd4 hrdc hprem hθ dec.slim
        hPe.isClosed hdisk }

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
