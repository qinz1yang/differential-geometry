module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderSaturated
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimVertical
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRestriction
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPiecesRest
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRemainderInSource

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
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem pieces {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    (Kc : CompactSlimChoice Bs) (er : RelativeEdgeRestriction Kc)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hσs : 0 ≤ σs)
    (hσs1 : σs ≤ 1 / 100) (hγ34 : γ ≤ 3 / 4) (hLΛ : 1000000 * Δ * Λ < 1 / 100000) :
    Kc.remainder ⊆ Bs.source 0 ∧ Kc.edgePiece ∩ Kc.remainder = Kc.verticalFace ∧
      Kc.remainder ∩ frontier Kc.M₂ =
        frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
      Kc.remainder = Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ∧
      ∀ p ∈ Kc.verticalFace ∩ Kc.horizontalFace, ∃! ℓ, er.faceFun ℓ (C.toChain.stageMap 1 p) = 0 := by
  have hX1 : Kc.remainder ⊆ Bs.source 0 :=
    Kc.remainder_subset_source Z hΔ hΛ hμ hσc hσs hσs1 hγ34 hLΛ
  exact Kc.pieces_of_rest er hX1
    (C.verticalFace_subset_remainder WF Kc er) (C.remainder_inter_frontier_subset WF Kc er)
    (Kc.remainder_saturated WF Z hX1)

theorem rim3 {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hμ : μ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) (hγ34 : γ ≤ 3 / 4)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs →
      BoundaryZeroDomains C.toChain Bs → ∀ Kc : CompactSlimChoice Bs,
      Kc.verticalFace ⊆ Kc.remainder ∧
        Kc.remainder ∩ frontier Kc.M₂ ⊆
          frontier Kc.M₂ \ relInterior (frontier Kc.M₂) Kc.horizontalFace ∧
        Bs.source 0 ∩ C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' Kc.remainder) ⊆
          Kc.remainder := by
  intro Bs WF Z Kc
  obtain ⟨er, -⟩ := C.exists_boundaryRelativeEdgeRestriction WF Z hrd hrd4 hrdc hprem hθ Kc
  exact ⟨C.verticalFace_subset_remainder WF Kc er,
    C.remainder_inter_frontier_subset WF Kc er,
    Kc.remainder_saturated WF Z
      (Kc.remainder_subset_source Z hΔ hΛ hμ hσc hσs hσs1 hγ34 hLΛ)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
