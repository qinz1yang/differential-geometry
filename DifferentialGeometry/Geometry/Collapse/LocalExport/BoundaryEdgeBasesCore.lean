module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentSet

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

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

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem basesCore_hemb (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2) (hd : γ + β 2 < 1 / 10)
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    ∀ st, Topology.IsEmbedding (fun x : C.toChain.nativeStageMap st ''
        (C.basesCore hβ2 hγ (by linarith) hb).source st =>
      C.toChain.later st x) := by
  intro st
  fin_cases st
  · exact C.circle_later_isEmbedding (by linarith) hβ2 hγ hd
  · exact C.edge_later_isEmbedding hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1
  · exact C.later_isEmbedding_two

theorem basesCore_edgeParent (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000)
    (hb : b ≤ 1 / (1000 * Δ)) (hc : c 2 < 1 / 100000)
    (hC : 100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0) * Λ * Δ < 1 / 1000000)
    (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) (hβc1 : βc ≤ 1 / 100000) :
    IsOpen C.edgeParentSet_near_four_delta ∧
      (C.basesCore hβ2 hγ (by linarith) hb).source 1 =
        C.edgeParentSet_near_four_delta ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} ∧
      C.edgeParentSet_near_four_delta ⊆
        C.toChain.stageMap 1 ⁻¹' (C.basesCore hβ2 hγ (by linarith) hb).base 1 ∧
      ∀ p ∈ C.edgeParentSet_near_four_delta, C.toChain.stageRank 1 p = 1 :=
  ⟨C.isOpen_edgeParentSet_near_four_delta, C.baseSource_one_eq_edgeParentSet_near_four_delta_inter_height_le,
    C.edgeParent_sub hμ hτ hσc hb hc hC hε0 hε hγc hγc1 hβc1,
    fun _ hp => C.edgeParent_rank_near_four_delta (by linarith) hb hp⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
