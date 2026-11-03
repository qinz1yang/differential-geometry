module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMarkerRow
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainPlacement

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

theorem augmentedBoundaryCoord_close_to_block {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord i (C.toChain.stage k p)).1 -
          (S.boundaryCollar.toBoundaryCollar.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i (C.toChain.stage k p)).2 -
          (S.boundaryCollar.toBoundaryCollar.block i p).2| < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      |(augmentedBoundaryCoord i z).1 - (S.boundaryCollar.toBoundaryCollar.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord i z).2 - (S.boundaryCollar.toBoundaryCollar.block i p).2| <
          20 * c 2 * rd := by
  have hstd := C.std
  exact C.toChain.actualSlots hrd hprem hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.1

theorem augmentedBoundaryCoord_snd_eq_one_on_safeBand (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
      ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
        (augmentedBoundaryCoord i (C.toChain.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      p ∈ S.boundaryCollar.toBoundaryCollar.collarBand i →
      32 < S.boundaryCollar.toBoundaryCollar.height i p →
      S.boundaryCollar.toBoundaryCollar.height i p < 78 →
        ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord i (C.toChain.stage k q)).2 = 1 := by
  have hstd := C.std
  exact C.toChain.row hθ hrd hrd4 hprem hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.1

include C in
theorem T_pos : 0 < T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, -, hT, -⟩ := C.std
  nlinarith only [hΔ, hT]

theorem zeroBlock_eq_zero_of_rho_gt (k : S.ZeroIdx) {p : W.Carrier}
    (hρ : 200 * S.zeroRadius k / T < S.rho p) :
    S.zeroBlockCLM k (S.boundaryOriginalMap p) = 0 ∧
      S.zeroBlockCLM k (C.toChain.g₁ p) = 0 ∧
      S.zeroBlockCLM k (C.toChain.g₂ p) = 0 ∧
      S.zeroBlockCLM k (C.toChain.E p) = 0 := by
  have hstd := C.std
  exact C.toChain.zeroBlock_eq_zero_on_actualSlots C.T_pos hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k hρ

theorem zeroBlock_stage_error_lt (k : S.ZeroIdx) (p : W.Carrier) :
    (∀ j : Fin 4, ‖S.zeroBlockCLM k (C.toChain.stage j p - S.boundaryOriginalMap p)‖ <
      200 * c 2 / T * S.zeroRadius k) ∧
    ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.zeroBlockCLM k (z - S.boundaryOriginalMap p)‖ <
        200 * c 2 / T * S.zeroRadius k := by
  have hstd := C.std
  exact C.toChain.zeroBlock_error_lt_on_actualSlots C.T_pos hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k p

theorem actualZeroDomain_subset_ball (k : S.ZeroIdx) :
    C.toChain.actualZeroDomain k ⊆ riemannianBallOf g k.1.val (S.zeroRadius k) := by
  have hstd := C.std
  exact C.toChain.actualZeroDomain_subset_ball hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k

theorem actualZeroDomain_cover (he : e ≤ 1 / 1000) (k : S.ZeroIdx)
    (q : W.pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius k) :
    q.val ∈ interior (C.toChain.actualZeroDomain k) := by
  have hstd := C.std
  exact C.toChain.actualZeroDomain_cover hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 he k q hq

theorem isCompact_actualZeroDomain (k : S.ZeroIdx) :
    IsCompact (C.toChain.actualZeroDomain k) := by
  have hstd := C.std
  exact C.toChain.isCompact_actualZeroDomain hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.1 hstd.2.2.2.1 hstd.2.2.2.2.1 hstd.2.2.2.2.2.1 hstd.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

theorem actualZeroDomain_pairwise_disjoint :
    Pairwise (Disjoint on C.toChain.actualZeroDomain) := by
  have hstd := C.std
  exact C.toChain.actualZeroDomain_pairwise_disjoint hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
