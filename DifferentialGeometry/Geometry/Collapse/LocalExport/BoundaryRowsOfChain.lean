module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreZeroBallInvariance
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier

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

theorem row_of_chain
    (h : Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)) {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
        augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
          S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
      (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
        ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
            S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
      ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
        ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
        ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
          20 * c 2 * rd) ∧
      (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
        |(augmentedBoundaryCoord i (C.toChain.stage k p)).1 -
            (S.boundaryCollar.toBoundaryCollar.block i p).1| < 20 * c 2 * rd ∧
        |(augmentedBoundaryCoord i (C.toChain.stage k p)).2 -
            (S.boundaryCollar.toBoundaryCollar.block i p).2| < 20 * c 2 * rd) ∧
      (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
        38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
        S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
        ∀ v : TangentSpace W.model x,
          |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
              S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
            c 2 * Real.sqrt (g.inner x v v)) := by
  obtain ⟨C⟩ := h
  exact ⟨C, C.on_boundary_chain hrd hprem, C.scalar_on_boundary_chain hrd hprem,
    C.derivative_on_boundary_chain⟩

theorem boundary_marker_row_of_chain
    (h : Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
        ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
          (augmentedBoundaryCoord i (C.toChain.stage k p)).2 = 1) ∧
      (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
        p ∈ S.boundaryCollar.toBoundaryCollar.collarBand i →
        32 < S.boundaryCollar.toBoundaryCollar.height i p →
        S.boundaryCollar.toBoundaryCollar.height i p < 78 →
          ∀ᶠ q in 𝓝 p, (augmentedBoundaryCoord i (C.toChain.stage k q)).2 = 1) ∧
      ∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
        ∀ p ∈ interior (S.boundaryCollar.toBoundaryCollar.safeBand i),
          mvfderiv W.model (fun y => (augmentedBoundaryCoord i (C.toChain.stage k y)).2) p =
            0 := by
  obtain ⟨C⟩ := h
  exact ⟨C, (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1, (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).2,
    (C.marker_on_boundary_chain hrd hrd4 hprem hθ).2⟩

theorem cusp_core_row_of_chain
    (h : Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ((∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
          (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
        BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
          (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
          S.toBoundarySupplyCore.zeroBall) ∧
      BoundaryCollar.BoundaryCuspCoreSpec S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall ∧
      (∀ (i : Fin S.boundaryCollar.cusp.count) (k : S.ZeroIdx),
        Disjoint (C.toChain.cuspCore i) (C.toChain.actualZeroDomain k)) ∧
      ∀ i : Fin S.boundaryCollar.cusp.count,
        ∃ Φ : ℝ → Diffeomorph W.model W.model W.Carrier W.Carrier ∞,
          ContMDiff (𝓘(ℝ, ℝ).prod W.model) W.model ∞ (fun q : ℝ × W.Carrier => Φ q.1 q.2) ∧
          (∀ x, Φ 0 x = x) ∧
          Φ 1 '' {x | S.boundaryCollar.toBoundaryCollar.level i x ≤ 40} = C.toChain.cuspCore i ∧
          ∀ (z : S.toBoundarySupplyCore.zeroIndex) (t : ℝ),
            ∀ x ∈ S.toBoundarySupplyCore.zeroBall z, Φ t x = x := by
  obtain ⟨C⟩ := h
  refine ⟨C, C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ,
    C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ,
    C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ, fun i => ?_⟩
  obtain ⟨-, Φ, -, -, h3, h4, -, -, -, -, -, h10, -, h12⟩ :=
    S.toBoundarySupplyCore.flow_fixes_zeroBalls DP.toBoundaryAugmentedData.separated
      ((C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i)
  exact ⟨Φ, h3, h4, h10, h12⟩

end DifferentialGeometry.Geometry.Collapse
