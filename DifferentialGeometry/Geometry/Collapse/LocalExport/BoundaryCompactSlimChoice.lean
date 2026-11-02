import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesFromEdgeAndSlimCharts
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimPiece
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimSourceBufferedChoice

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

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspFront_eq_fibre_of_boundarySlimCut {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100)
    {Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))}
    (hK : BoundarySlimCut Bs Kset) (i : Fin S.boundaryCollar.cusp.count)
    (hi : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y ∈ Kset ∩ Bs.slimBaseDomain, C.toChain.cuspFront i = Bs.fibre 2 y ∧
      C.toChain.cuspFront i ⊆ Bs.slimPieceOf Kset ∧
      C.toChain.cuspFront i ⊆ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement (Bs.slimPieceOf Kset) ∧
      C.toChain.cuspFront i ⊆ frontier (Bs.slimPieceOf Kset) ∧
      Disjoint (C.toChain.cuspFront i) (Bs.M₂Of Kset) := by
  obtain ⟨y, -, hfib⟩ := C.cuspFront_eq_fibre_of_nonempty_inter_source WF hrd hrd4 hrdc hprem hθ i hi
  have hF := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  have hHf : C.toChain.cuspFront i ⊆ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := fun x hx =>
    hF ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨p, hp, hpX⟩ := hi
  have hpy : C.toChain.stageMap 2 p = y := by
    have hp' : p ∈ Bs.fibre 2 y := hfib.le hp
    exact hp'.2
  have hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := C.toChain.isClosed_M₁.frontier_subset (hHf hp)
  have hyK : y ∈ Kset := by
    have h := hK.faces_subset ⟨p, ⟨hHf hp, hpX⟩, hpy⟩
    obtain ⟨-, O, -, hyO, hOK⟩ := mem_relInterior_iff.mp h
    exact hOK ⟨hyO, ((Bs.image_eq 2).le ⟨p, hpX, hpy⟩ : y ∈ Bs.base 2)⟩
  have hyD : y ∈ Bs.slimBaseDomain := ⟨p, ⟨hpM, hpX⟩, hpy⟩
  have hHS : C.toChain.cuspFront i ⊆ Bs.slimPieceOf Kset := fun q hq => by
    have hq' : q ∈ Bs.fibre 2 y := hfib.le hq
    exact ⟨hq'.1, show C.toChain.stageMap 2 q ∈ Kset ∩ Bs.slimBaseDomain from
      hq'.2.symm ▸ ⟨hyK, hyD⟩⟩
  have hHrel : C.toChain.cuspFront i ⊆
      relInterior C.toChain.zeroDomainCuspCoreInteriorComplement (Bs.slimPieceOf Kset) := fun q hq =>
    hK.piece_inter_frontier_subset ⟨hHS hq, hHf hq⟩
  refine ⟨y, ⟨hyK, hyD⟩, hfib, hHS, hHrel, fun q hq => ?_, ?_⟩
  · exact ⟨subset_closure (hHS hq),
      fun hqi => (hHf hq).2 (interior_mono (Z.slimPieceOf_subset_M₁ Kset) hqi)⟩
  · refine Set.disjoint_left.mpr fun q hq hq2 => hq2.2 (hHrel hq)

theorem exists_boundaryCompactSlimChoice_clauses {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ Kc : CompactSlimChoice Bs,
      (Kc.piece ∩ Kc.M₂ = frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∧
        frontier Kc.M₂ = (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece) ∪
          (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement) ∧
        Disjoint (frontier C.toChain.zeroDomainCuspCoreInteriorComplement \ Kc.piece)
          (frontier Kc.piece \ frontier C.toChain.zeroDomainCuspCoreInteriorComplement)) ∧
      (∀ i : Fin S.boundaryCollar.cusp.count, (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty →
        ∃ y ∈ Kc.K₃ ∩ Bs.slimBaseDomain, C.toChain.cuspFront i = Bs.fibre 2 y ∧
          C.toChain.cuspFront i ⊆ Kc.piece ∧
          C.toChain.cuspFront i ⊆ relInterior C.toChain.zeroDomainCuspCoreInteriorComplement Kc.piece ∧
          Disjoint (C.toChain.cuspFront i) Kc.M₂) ∧
      Kc.M₂ ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} := by
  obtain ⟨At⟩ := WF.slimBase_graphAtlas
  obtain ⟨Ki⟩ := C.nonempty_slimChartIntervals_of_sourceBufferedFive WF Z hεr hrd hrd4 hrdc hprem hθ At
  obtain ⟨Kc, -, -⟩ := exists_compactSlimChoice_of_intervals_of_sourceBufferedFive WF Ki
  refine ⟨Kc, slimCut_faces Z Kc.slimCut, fun i hi => ?_,
    BoundaryStageChain.M₂Of_subset_buffer (Bs := Bs) Kc.K₃⟩
  obtain ⟨y, hy, hfib, hS, hrel, -, hdis⟩ :=
    C.cuspFront_eq_fibre_of_boundarySlimCut WF Z hrd hrd4 hrdc hprem hθ Kc.slimCut i hi
  exact ⟨y, hy, hfib, hS, hrel, hdis⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
