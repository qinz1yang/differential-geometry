module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPiecesCorners
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderInSource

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
    Λz θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ} {Bs : Bases C}

namespace CompactSlimChoice

theorem isCompact_remainder (Kc : CompactSlimChoice Bs) :
    IsCompact Kc.remainder :=
  (isClosed_sdiff_relInterior Kc.isClosed_M₂ Kc.edgePiece).isCompact

theorem M₂_eq_edgePiece_union_remainder (Kc : CompactSlimChoice Bs) :
    Kc.M₂ = Kc.edgePiece ∪ Kc.remainder := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => hx.1) fun x hx => hx.1)
  by_cases h : x ∈ relInterior Kc.M₂ Kc.edgePiece
  · exact Or.inl (relInterior_subset_right _ _ h)
  · exact Or.inr ⟨hx, h⟩

theorem piece_decomposition (Z : BoundaryZeroDomains C Bs)
    (Kc : CompactSlimChoice Bs) (er : RelativeEdgeRestriction Kc)
    (hΔ : 2 ≤ Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hn : 1140 * Δ ≤ 35 * (n : ℝ)) (hT : 1000 * Δ ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hb : b < 1 / 1000000) (hs : s < 1 / 1000000) (hβ2 : β 2 < 1 / 1000000)
    (hσL : (edgeReplacementScale Δ)⁻¹ ≤ Lmax) (hbη : b ≤ edgeReplacementCutoff Δ)
    (h3b : 3 * b ≤ edgeReplacementScale Δ) (hbH : b * (2 * (20 * Δ + 1)) ≤ 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hμΔ : μ * Δ < 1 / 10000) (hγ34 : γ ≤ 3 / 4) :
    IsCompact Kc.edgePiece ∧ IsCompact Kc.remainder ∧ Kc.M₂ = Kc.edgePiece ∪ Kc.remainder ∧
      Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder ⊆ Kc.verticalFace ∧
      frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ⊆
        Kc.remainder ∩ frontier Kc.M₂ ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.stageMap 1 p) = 0 :=
  ⟨Kc.isCompact_edgePiece Z hΔ hΛ hμ hτ hσc hn hT hσs hσs1 hb hs hβ2 hσL hbη h3b hbH hLΛ hμΔ,
    Kc.isCompact_remainder, Kc.M₂_eq_edgePiece_union_remainder,
    Kc.remainder_subset_source Z (by linarith only [hΔ]) hΛ hμ hσc hσs hσs1 hγ34 hLΛ,
    Kc.edgePiece_inter_remainder_subset, Kc.frontier_sdiff_subset_remainder,
    fun _ hp => er.corner_unique hp⟩

end CompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
