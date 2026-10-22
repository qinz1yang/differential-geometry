import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreChainEApplicationsBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFrontierM1BGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreZeroFixBGR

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

theorem bcg04_row_of_chain_BGR
    (h : Nonempty (BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    ∃ C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj,
      ((∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
        augmentedBoundaryCoord_BC7C i (C.toChain.stage k p) = (0, 0) ∧
          S.packet.toBoundaryCollarPacket.block i p = (0, 0)) ∧
      (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
        ‖S.boundaryBlockCLM_BAUGC i (C.toChain.stage k p) -
            S.boundaryBlockCLM_BAUGC i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
      ∀ (i : Fin S.packet.cusp.count) (p : W.Carrier),
        ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
        ‖S.boundaryBlockCLM_BAUGC i z - S.boundaryBlockCLM_BAUGC i (S.boundaryOriginalMap p)‖ <
          20 * c 2 * rd) ∧
      (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
        |(augmentedBoundaryCoord_BC7C i (C.toChain.stage k p)).1 -
            (S.packet.toBoundaryCollarPacket.block i p).1| < 20 * c 2 * rd ∧
        |(augmentedBoundaryCoord_BC7C i (C.toChain.stage k p)).2 -
            (S.packet.toBoundaryCollarPacket.block i p).2| < 20 * c 2 * rd) ∧
      (∀ (i : Fin S.packet.cusp.count), ∀ x ∈ S.packet.toBoundaryCollarPacket.collarBand_BAUGA i,
        38 ≤ S.packet.toBoundaryCollarPacket.height i x →
        S.packet.toBoundaryCollarPacket.height i x ≤ 42 →
        ∀ v : TangentSpace W.model x,
          |mvfderiv W.model (fun y => chainBoundaryU_BCG6K C.toChain.E i y -
              S.packet.toBoundaryCollarPacket.height i y) x v| ≤
            c 2 * Real.sqrt (g.inner x v v)) := by
  obtain ⟨C⟩ := h
  exact ⟨C, C.bcg04_on_boundary_chain_BGR hrd hprem, C.bcg04_scalar_on_boundary_chain_BGR hrd hprem,
    C.bcg04_derivative_on_boundary_chain_BGR⟩

theorem bcg05_row_of_chain_BGR
    (h : Nonempty (BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj,
      (∀ (k : Fin 4) (i : Fin S.packet.cusp.count),
        ∀ p ∈ S.packet.toBoundaryCollarPacket.safeBand_BAUGA i,
          (augmentedBoundaryCoord_BC7C i (C.toChain.stage k p)).2 = 1) ∧
      (∀ (k : Fin 4) (i : Fin S.packet.cusp.count) (p : W.Carrier),
        p ∈ S.packet.toBoundaryCollarPacket.collarBand_BAUGA i →
        32 < S.packet.toBoundaryCollarPacket.height i p →
        S.packet.toBoundaryCollarPacket.height i p < 78 →
          ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord_BC7C i (C.toChain.stage k q)).2 = 1) ∧
      ∀ (k : Fin 4) (i : Fin S.packet.cusp.count),
        ∀ p ∈ interior (S.packet.toBoundaryCollarPacket.safeBand_BAUGA i),
          mvfderiv W.model (fun y => (augmentedBoundaryCoord_BC7C i (C.toChain.stage k y)).2) p =
            0 := by
  obtain ⟨C⟩ := h
  exact ⟨C, (C.bcg05_row_BGR hθ hrd hrd4 hprem).1, (C.bcg05_row_BGR hθ hrd hrd4 hprem).2,
    (C.bcg05_on_boundary_chain_BGR hrd hrd4 hprem hθ).2⟩

theorem bcg06_row_of_chain_BGR
    (h : Nonempty (BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj,
      ((∀ i, S.packet.toBoundaryCollarPacket.BoundaryCuspCoreComponent_BCG6K
          (chainBoundaryU_BCG6K C.toChain.E) (chainBoundaryV_BCG6K C.toChain.E) i) ∧
        BoundaryCollarPacket.BoundaryGeometricOutput_BCG6K S.packet.toBoundaryCollarPacket
          (chainBoundaryU_BCG6K C.toChain.E) (chainBoundaryV_BCG6K C.toChain.E)
          S.toBoundarySupplyCore.zeroBall_BCG6K) ∧
      BoundaryCollarPacket.BoundaryCuspCoreSpec_BCG6K S.packet.toBoundaryCollarPacket
        (chainBoundaryU_BCG6K C.toChain.E) (chainBoundaryV_BCG6K C.toChain.E)
        S.toBoundarySupplyCore.zeroBall_BCG6K ∧
      (∀ (i : Fin S.packet.cusp.count) (k : S.ZeroIdx_BAUGC),
        Disjoint (C.toChain.cuspCore_BIF i) (C.toChain.actualZeroDomain_BIFc k)) ∧
      ∀ i : Fin S.packet.cusp.count,
        ∃ Φ : ℝ → Diffeomorph W.model W.model W.Carrier W.Carrier ∞,
          ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞ (fun q : ℝ × W.Carrier => Φ q.1 q.2) ∧
          (∀ x, Φ 0 x = x) ∧
          Φ 1 '' {x | S.packet.toBoundaryCollarPacket.level i x ≤ 40} = C.toChain.cuspCore_BIF i ∧
          ∀ (z : S.toBoundarySupplyCore.zeroIndex_BCG6K) (t : ℝ),
            ∀ x ∈ S.toBoundarySupplyCore.zeroBall_BCG6K z, Φ t x = x := by
  obtain ⟨C⟩ := h
  refine ⟨C, C.bcg06_on_boundary_chain_BGR hrd hrd4 hrdc hprem hθ,
    C.bcg06_coreSpec_on_chain_BGR hrd hrd4 hrdc hprem hθ,
    C.cuspCore_disjoint_actualZeroDomain_BGR hrd hrd4 hrdc hprem hθ, fun i => ?_⟩
  obtain ⟨-, Φ, -, -, h3, h4, -, -, -, -, -, h10, -, h12⟩ :=
    S.toBoundarySupplyCore.flow_fixes_zeroBalls_BGR DP.toBoundaryAugmentedData.separated
      ((C.bcg06_on_boundary_chain_BGR hrd hrd4 hrdc hprem hθ).1 i)
  exact ⟨Φ, h3, h4, h10, h12⟩

end DifferentialGeometry.Geometry.Collapse
