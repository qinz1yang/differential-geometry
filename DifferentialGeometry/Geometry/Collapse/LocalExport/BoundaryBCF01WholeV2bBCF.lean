import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspTorusClauseBCF
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimChoiceV2bOBD
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryV2bConsumersBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryActualZeroDomainsBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesV2bProductionOWF
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimAtlasBCF

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedDataPV3 S (actualSlotsV2_BAUGD S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspTorus_clause_V2b_BCF {Bs : BoundaryGaf02BasesV2 C.toChain}
    (WF : BoundaryWholeFiberSpecV2b C.toChain Bs) (Z : BoundaryActualZeroDomains_BIFc C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    {Kset : Set (BoundaryAmbient_BIF S.IntTag_BAUGA (Fin S.packet.cusp.count))}
    (hK : BoundarySlimCut_BIFc Bs Kset) (i : Fin S.packet.cusp.count)
    (hi : (C.toChain.cuspFront_BIF i ∩ Bs.source 2).Nonempty) :
    ∃ y ∈ Kset ∩ Bs.slimBaseDomain_BIFc, C.toChain.cuspFront_BIF i = Bs.fibre 2 y ∧
      C.toChain.cuspFront_BIF i ⊆ Bs.slimPieceOf_BIFc Kset ∧
      C.toChain.cuspFront_BIF i ⊆ relInterior_BIF C.toChain.M₁_BIFc (Bs.slimPieceOf_BIFc Kset) ∧
      C.toChain.cuspFront_BIF i ⊆ frontier (Bs.slimPieceOf_BIFc Kset) ∧
      Disjoint (C.toChain.cuspFront_BIF i) (Bs.M₂Of_BIFc Kset) := by
  obtain ⟨y, -, hfib⟩ := C.cuspFront_eq_slimFibre_direct_V2b_BGR WF hrd hrd4 hrdc hprem hθ i hi
  have hF := C.frontier_M₁_BGR Z hrd hrd4 hrdc hprem hθ
  have hHf : C.toChain.cuspFront_BIF i ⊆ frontier C.toChain.M₁_BIFc := fun x hx =>
    hF ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨p, hp, hpX⟩ := hi
  have hpy : C.toChain.stageMap 2 p = y := by
    have hp' : p ∈ Bs.fibre 2 y := hfib.le hp
    exact hp'.2
  have hpM : p ∈ C.toChain.M₁_BIFc := C.toChain.isClosed_M₁_BCF.frontier_subset (hHf hp)
  have hyK : y ∈ Kset := by
    have h := hK.faces_subset ⟨p, ⟨hHf hp, hpX⟩, hpy⟩
    obtain ⟨-, O, -, hyO, hOK⟩ := mem_relInterior_iff_BCF.mp h
    exact hOK ⟨hyO, ((Bs.image_eq 2).le ⟨p, hpX, hpy⟩ : y ∈ Bs.base 2)⟩
  have hyD : y ∈ Bs.slimBaseDomain_BIFc := ⟨p, ⟨hpM, hpX⟩, hpy⟩
  have hHS : C.toChain.cuspFront_BIF i ⊆ Bs.slimPieceOf_BIFc Kset := fun q hq => by
    have hq' : q ∈ Bs.fibre 2 y := hfib.le hq
    exact ⟨hq'.1, show C.toChain.stageMap 2 q ∈ Kset ∩ Bs.slimBaseDomain_BIFc from
      hq'.2.symm ▸ ⟨hyK, hyD⟩⟩
  have hHrel : C.toChain.cuspFront_BIF i ⊆
      relInterior_BIF C.toChain.M₁_BIFc (Bs.slimPieceOf_BIFc Kset) := fun q hq =>
    hK.piece_inter_frontier_subset_BCF ⟨hHS hq, hHf hq⟩
  refine ⟨y, ⟨hyK, hyD⟩, hfib, hHS, hHrel, fun q hq => ?_, ?_⟩
  · exact ⟨subset_closure (hHS hq),
      fun hqi => (hHf hq).2 (interior_mono (Z.slimPieceOf_subset_M₁_BIF Kset) hqi)⟩
  · refine Set.disjoint_left.mpr fun q hq hq2 => hq2.2 (hHrel hq)

theorem exists_boundaryCompactSlimChoiceV2_clauses_V2b_BCF {Bs : BoundaryGaf02BasesV2 C.toChain}
    (WF : BoundaryWholeFiberSpecV2b C.toChain Bs) (Z : BoundaryActualZeroDomains_BIFc C.toChain Bs)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ Kc : BoundaryCompactSlimChoiceV2 Bs,
      (Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.M₁_BIFc ∧
        frontier Kc.M₂ = (frontier C.toChain.M₁_BIFc \ Kc.piece) ∪
          (frontier Kc.piece \ frontier C.toChain.M₁_BIFc) ∧
        Disjoint (frontier C.toChain.M₁_BIFc \ Kc.piece)
          (frontier Kc.piece \ frontier C.toChain.M₁_BIFc)) ∧
      (∀ i : Fin S.packet.cusp.count, (C.toChain.cuspFront_BIF i ∩ Bs.source 2).Nonempty →
        ∃ y ∈ Kc.K₃ ∩ Bs.slimBaseDomain_BIFc, C.toChain.cuspFront_BIF i = Bs.fibre 2 y ∧
          C.toChain.cuspFront_BIF i ⊆ Kc.piece ∧
          C.toChain.cuspFront_BIF i ⊆ relInterior_BIF C.toChain.M₁_BIFc Kc.piece ∧
          Disjoint (C.toChain.cuspFront_BIF i) Kc.M₂) ∧
      Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  obtain ⟨At⟩ := WF.slimBase_graphAtlas_OBD
  obtain ⟨Ki⟩ := C.exists_slimChartIntervals_OBD WF Z hεr hrd hrd4 hrdc hprem hθ At
  obtain ⟨Kc, -, -⟩ := exists_compactSlimChoiceV2_of_intervals_OBD WF Ki
  refine ⟨Kc, bcf01_faces_BCF01 Z Kc.slimCut_BIFc, fun i hi => ?_,
    BoundaryGaf02Chain.M₂Of_subset_buffer_BCF01 (Bs := Bs) Kc.K₃⟩
  obtain ⟨y, hy, hfib, hS, hrel, -, hdis⟩ :=
    C.cuspTorus_clause_V2b_BCF WF Z hrd hrd4 hrdc hprem hθ Kc.slimCut_BIFc i hi
  exact ⟨y, hy, hfib, hS, hrel, hdis⟩

theorem exists_bcf01_of_A4_BCF
    (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10) (hK : 5 ≤ K)
    (hn : 32 * (1000000 * Δ) ≤ (n : ℝ)) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b ≤ 1 / (1000 * Δ))
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ (Bs : BoundaryGaf02BasesV2 C.toChain) (_ : BoundaryWholeFiberSpecV2b C.toChain Bs)
      (_ : BoundaryActualZeroDomains_BIFc C.toChain Bs)
      (Kc : BoundaryCompactSlimChoiceV2 Bs),
      (Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.M₁_BIFc ∧
        frontier Kc.M₂ = (frontier C.toChain.M₁_BIFc \ Kc.piece) ∪
          (frontier Kc.piece \ frontier C.toChain.M₁_BIFc) ∧
        Disjoint (frontier C.toChain.M₁_BIFc \ Kc.piece)
          (frontier Kc.piece \ frontier C.toChain.M₁_BIFc)) ∧
      (∀ i : Fin S.packet.cusp.count, (C.toChain.cuspFront_BIF i ∩ Bs.source 2).Nonempty →
        ∃ y ∈ Kc.K₃ ∩ Bs.slimBaseDomain_BIFc, C.toChain.cuspFront_BIF i = Bs.fibre 2 y ∧
          C.toChain.cuspFront_BIF i ⊆ Kc.piece ∧
          C.toChain.cuspFront_BIF i ⊆ relInterior_BIF C.toChain.M₁_BIFc Kc.piece ∧
          Disjoint (C.toChain.cuspFront_BIF i) Kc.M₂) ∧
      Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  obtain ⟨Bs, WF⟩ := C.exists_boundaryGaf02BasesV2b_OWF hβ2 hγ hd hK hn hμ hτ hσc hb
    C.validity.c_two_lt_E4 hC hε0 hε hγc hγc1 hβc1
  obtain ⟨Z⟩ := C.exists_boundaryActualZeroDomains_BGR WF hεr he hrd hrd4 hrdc hprem hθ
  obtain ⟨Kc, h⟩ := C.exists_boundaryCompactSlimChoiceV2_clauses_V2b_BCF WF Z hεr hrd hrd4 hrdc
    hprem hθ
  exact ⟨Bs, WF, Z, Kc, h⟩

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse
