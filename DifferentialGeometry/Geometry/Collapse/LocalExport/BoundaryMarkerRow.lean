module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRigidityChainAdjustment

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

theorem BoundaryStageChain.row
    {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
      W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
    {DP : BoundaryAugmentedPlaneModel S (Collapse.actualSlots S) Γ Sg eg} {Kj : ℕ}
    {Ξ c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
    (C : BoundaryStageChain DP.toBoundaryAugmentedData Kj Ξ Sg eg c cw bcut bder κ)
    (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      p ∈ S.boundaryCollar.toBoundaryCollar.collarBand i →
      32 < S.boundaryCollar.toBoundaryCollar.height i p →
      S.boundaryCollar.toBoundaryCollar.height i p < 78 →
        ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord i (C.stage k q)).2 = 1 := by
  have h := C.boundary_marker_eq_one hθ hrd hrd4 hprem hΛ hΔ hΛΔ
  refine ⟨h, fun k i p hp h1 h2 => ?_⟩
  have hO : IsOpen (S.boundaryCollar.toBoundaryCollar.collarBand i ∩
      {y | 32 < S.boundaryCollar.toBoundaryCollar.height i y ∧
        S.boundaryCollar.toBoundaryCollar.height i y < 78}) :=
    (S.boundaryCollar.toBoundaryCollar.isOpen_collarBand i).inter
      ((isOpen_lt continuous_const
        (S.boundaryCollar.toBoundaryCollar.contMDiff_height i).continuous).inter
      (isOpen_lt (S.boundaryCollar.toBoundaryCollar.contMDiff_height i).continuous continuous_const))
  filter_upwards [hO.mem_nhds ⟨hp, h1, h2⟩] with q hq
  exact h k i q ⟨hq.1, hq.2.1.le, hq.2.2.le⟩

end DifferentialGeometry.Geometry.Collapse
