module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRemovedRegionBuffer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimFibreEquality

@[expose] public section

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
    δn n B oM}

namespace BoundaryStageChain

variable {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

theorem M₂Of_subset_buffer
    (Kset : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) :
    Bs.M₂Of Kset ⊆ {p | ENNReal.ofReal 35 ≤ distanceToBoundary W g p} :=
  sdiff_subset.trans (C.M₁_subset_buffer (⋃ k, C.actualZeroDomain k))

end BoundaryStageChain

variable {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem cuspTorus_clause {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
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
  obtain ⟨y, -, hfib⟩ := C.cuspFront_eq_slimFibre WF Z hrd hrd4 hrdc hprem hθ i hi
  have hF := C.frontier_M₁ Z hrd hrd4 hrdc hprem hθ
  have hHf : C.toChain.cuspFront i ⊆ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := fun x hx =>
    hF ▸ Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
  obtain ⟨p, hp, hpX⟩ := hi
  have hpy : C.toChain.stageMap 2 p = y := by
    have hp' : p ∈ Bs.fibre 2 y := hfib ▸ hp
    exact hp'.2
  have hpM : p ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := C.toChain.isClosed_M₁.frontier_subset (hHf hp)
  have hyK : y ∈ Kset := by
    have h := hK.faces_subset ⟨p, ⟨hHf hp, hpX⟩, hpy⟩
    obtain ⟨-, O, -, hyO, hOK⟩ := mem_relInterior_iff.mp h
    exact hOK ⟨hyO, (Bs.image_eq 2 ▸ ⟨p, hpX, hpy⟩ : y ∈ Bs.base 2)⟩
  have hyD : y ∈ Bs.slimBaseDomain := ⟨p, ⟨hpM, hpX⟩, hpy⟩
  have hHS : C.toChain.cuspFront i ⊆ Bs.slimPieceOf Kset := fun q hq => by
    have hq' : q ∈ Bs.fibre 2 y := hfib ▸ hq
    exact ⟨hq'.1, by rw [mem_preimage, hq'.2]; exact ⟨hyK, hyD⟩⟩
  have hHrel : C.toChain.cuspFront i ⊆
      relInterior C.toChain.zeroDomainCuspCoreInteriorComplement (Bs.slimPieceOf Kset) := fun q hq =>
    hK.piece_inter_frontier_subset ⟨hHS hq, hHf hq⟩
  refine ⟨y, ⟨hyK, hyD⟩, hfib, hHS, hHrel, fun q hq => ?_, ?_⟩
  · have hqM : q ∈ C.toChain.zeroDomainCuspCoreInteriorComplement := C.toChain.isClosed_M₁.frontier_subset (hHf hq)
    have hqn : q ∉ interior C.toChain.zeroDomainCuspCoreInteriorComplement := by
      have h := hHf hq
      rw [C.toChain.isClosed_M₁.frontier_eq] at h
      exact h.2
    refine ⟨subset_closure (hHS hq), fun hqi => hqn ?_⟩
    exact interior_mono (Z.slimPieceOf_subset_M₁ Kset) hqi
  · refine Set.disjoint_left.mpr fun q hq hq2 => hq2.2 (hHrel hq)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
