module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionExistence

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

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem frontier_M₁_eq_zeroFaces_union_cuspFronts (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    frontier C.toChain.zeroDomainCuspCoreInteriorComplement =
      (⋃ k, C.toChain.actualZeroFace k) ∪ ⋃ i, C.toChain.cuspFront i := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact C.frontier_M₁_of_defining Zd hrd hrd4 hrdc hprem hθ

theorem zeroDefining_domain_frontier (hεr : εr < 1 / 2) :
    ∃ F : S.ZeroIdx → W.Carrier → ℝ, (∀ k, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (F k)) ∧
      (∀ k, C.toChain.actualZeroDomain k = {p | F k p ≤ 0}) ∧
      ∀ k, frontier (C.toChain.actualZeroDomain k) = {p | F k p = 0} := by
  obtain ⟨Zd⟩ := C.exists_boundaryZeroDefining hεr
  exact ⟨Zd.defFn, Zd.defFn_smooth, Zd.domain_eq, fun k => (Zd.frontier_eq k).trans (Zd.face_eq k)⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
