import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryGaf02ChainE
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryMarkerRowBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainPlacementBGR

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

theorem bcg04_row_BGR {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord_BC7C i (C.toChain.stage k p) = (0, 0) ∧
        S.packet.toBoundaryCollarPacket.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
      |(augmentedBoundaryCoord_BC7C i (C.toChain.stage k p)).1 -
          (S.packet.toBoundaryCollarPacket.block i p).1| < 20 * c 2 * rd ∧
      |(augmentedBoundaryCoord_BC7C i (C.toChain.stage k p)).2 -
          (S.packet.toBoundaryCollarPacket.block i p).2| < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.packet.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      |(augmentedBoundaryCoord_BC7C i z).1 - (S.packet.toBoundaryCollarPacket.block i p).1| <
          20 * c 2 * rd ∧
      |(augmentedBoundaryCoord_BC7C i z).2 - (S.packet.toBoundaryCollarPacket.block i p).2| <
          20 * c 2 * rd := by
  have hstd := C.std
  exact C.toChain.bcg04_actualSlotsV2_BGR hrd hprem hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.1

theorem bcg05_row_BGR (hθ : θ < 1 / 100) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    (∀ (k : Fin 4) (i : Fin S.packet.cusp.count),
      ∀ p ∈ S.packet.toBoundaryCollarPacket.safeBand_BAUGA i,
        (augmentedBoundaryCoord_BC7C i (C.toChain.stage k p)).2 = 1) ∧
    ∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
      p ∈ S.packet.toBoundaryCollarPacket.collarBand_BAUGA i →
      32 < S.packet.toBoundaryCollarPacket.height i p →
      S.packet.toBoundaryCollarPacket.height i p < 78 →
        ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord_BC7C i (C.toChain.stage k q)).2 = 1 := by
  have hstd := C.std
  exact C.toChain.bcg05_row_BGR hθ hrd hrd4 hprem hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.1

include C in
theorem T_pos_BGR : 0 < T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hΔ, -, -, -, hT, -⟩ := C.std
  nlinarith only [hΔ, hT]

theorem zsp01_ZI_BGR (k : S.ZeroIdx_BAUGC) {p : W.Carrier}
    (hρ : 200 * S.zeroRadius_BAUGC k / T < S.rho p) :
    S.zeroBlockCLM_BAUGC k (S.boundaryOriginalMap p) = 0 ∧
      S.zeroBlockCLM_BAUGC k (C.toChain.g₁ p) = 0 ∧
      S.zeroBlockCLM_BAUGC k (C.toChain.g₂ p) = 0 ∧
      S.zeroBlockCLM_BAUGC k (C.toChain.E p) = 0 := by
  have hstd := C.std
  exact C.toChain.zsp01_ZI_actualSlotsV2_BGR C.T_pos_BGR hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k hρ

theorem zsp01_ZE_BGR (k : S.ZeroIdx_BAUGC) (p : W.Carrier) :
    (∀ j : Fin 4, ‖S.zeroBlockCLM_BAUGC k (C.toChain.stage j p - S.boundaryOriginalMap p)‖ <
      200 * c 2 / T * S.zeroRadius_BAUGC k) ∧
    ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.zeroBlockCLM_BAUGC k (z - S.boundaryOriginalMap p)‖ <
        200 * c 2 / T * S.zeroRadius_BAUGC k := by
  have hstd := C.std
  exact C.toChain.zsp01_ZE_actualSlotsV2_BGR C.T_pos_BGR hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k p

theorem actualZeroDomain_subset_ball_BGR (k : S.ZeroIdx_BAUGC) :
    C.toChain.actualZeroDomain_BIFc k ⊆ riemannianBallOf g k.1.val (S.zeroRadius_BAUGC k) := by
  have hstd := C.std
  exact C.toChain.actualZeroDomain_subset_ball_BGR hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 k

theorem actualZeroDomain_cover_BGR (he : e ≤ 1 / 1000) (k : S.ZeroIdx_BAUGC)
    (q : W.pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius_BAUGC k) :
    q.val ∈ interior (C.toChain.actualZeroDomain_BIFc k) := by
  have hstd := C.std
  exact C.toChain.actualZeroDomain_cover_BGR hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 he k q hq

theorem isCompact_actualZeroDomain_BGR (k : S.ZeroIdx_BAUGC) :
    IsCompact (C.toChain.actualZeroDomain_BIFc k) := by
  have hstd := C.std
  exact C.toChain.isCompact_actualZeroDomain_BGR hstd.1 hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.1 hstd.2.2.2.1 hstd.2.2.2.2.1 hstd.2.2.2.2.2.1 hstd.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k

theorem actualZeroDomain_pairwise_disjoint_BGR :
    Pairwise (Disjoint on C.toChain.actualZeroDomain_BIFc) := by
  have hstd := C.std
  exact C.toChain.actualZeroDomain_pairwise_disjoint_BGR hstd.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hstd.2.2.2.2.2.2.2.2.2.2.2.2.1

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse
