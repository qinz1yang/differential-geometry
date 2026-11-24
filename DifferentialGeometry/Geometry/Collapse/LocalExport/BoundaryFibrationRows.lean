module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreZeroBallInvariance
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspFrontSlimFibre
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimDomainFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCoreSaturation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainDefiningFunctionExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsIsPLBallSupersetOfExteriorCompression
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Topology.Fibration.LocalProductChart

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

attribute [local instance] interiorCharted interiorManifold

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

theorem rowAll {rd : ℝ} (hrd : 0 < rd)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2) :
      (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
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
            c 2 * Real.sqrt (g.inner x v v))) :=
  ⟨C.on_boundary_chain hrd hprem, C.scalar_on_boundary_chain hrd hprem,
    C.derivative_on_boundary_chain⟩

theorem boundary_marker_row {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
      ((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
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
            0) :=
  ⟨(C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1, (C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).2,
    (C.marker_on_boundary_chain hrd hrd4 hprem hθ).2⟩

theorem cusp_core_row {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
      (((∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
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
            ∀ x ∈ S.toBoundarySupplyCore.zeroBall z, Φ t x = x) := by
  refine ⟨C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ,
    C.coreSpec_on_chain hrd hrd4 hrdc hprem hθ,
    C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ, fun i => ?_⟩
  obtain ⟨-, Φ, -, -, h3, h4, -, -, -, -, -, h10, -, h12⟩ :=
    S.toBoundarySupplyCore.flow_fixes_zeroBalls DP.toBoundaryAugmentedData.separated
      ((C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1 i)
  exact ⟨Φ, h3, h4, h10, h12⟩

end BoundaryStageChainWithBounds

theorem boundary_rows (Kj : ℕ) {cadj ν : ℝ} (hcadj : 0 < cadj)
    (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ),
      BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
      0 < ηc ∧ 0 < θt ∧ θt < 1 ∧
      ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
      ∃ η₁ θs Lc η₀ : ℝ, 0 < η₁ ∧ 0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
          Λz θ W g δn n B oM),
        0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 →
        0 < b → e ≤ 1 / 10 → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        σs ∈ Icc (0 : ℝ) 1 → σc ∈ Icc (0 : ℝ) 1 → γc ∈ Icc (0 : ℝ) 1 → εr ∈ Icc (0 : ℝ) 1 →
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
        b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
        ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg 0 / 2 →
        0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
        σc ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / 2 / (20 * egpGraphConst) / 100 →
        0 < σs → σs ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg 1 / 2 / (20 * egpGraphConst) / 100 → 0 < ζ →
        ζ ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
        σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
        0 ≤ θ → (∀ j, 16 * bmConst * θ ≤ eg j) →
        S.SeparatedCollarZero →
        ∀ {rd : ℝ}, 0 < rd → rd < 1 / 10000 → 20 * (c 2 + 1) * rd < 1 / 1000000 →
        1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2 →
        θ < 1 / 100 →
        ∃ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
          ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
              boundaryDerivBound cutoffKappa cadj,
            (∀ st, ∃ O, C.toChain.slot st = .active O) ∧
      (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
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
            c 2 * Real.sqrt (g.inner x v v))) ∧
      ((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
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
            0) ∧
      (((∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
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
            ∀ x ∈ S.toBoundarySupplyCore.zeroBall z, Φ t x = x) := by
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, hval, σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, hP⟩ :=
    exists_stageChain_of_boundarySupply Kj hcadj hν hν1
  refine ⟨Ξ, Γ, Sg, eg, c, cw, hval, σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1,
    fun β₂ hβ₂ hβ₂' Δ hΔ => ?_⟩
  obtain ⟨η₁, θs, Lc, η₀, hη₁, hθs, hθs1, hLc, hη₀, hP'⟩ := hP β₂ hβ₂ hβ₂' Δ hΔ
  refine ⟨η₁, θs, Lc, η₀, hη₁, hθs, hθs1, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W hconn g δn n B oM S
    r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26
    c27 c28 c29 c30 c31 c32 c33 c34 c35 c36
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    f1 f2 f3 f4 f5 f6 hθ0 h1 hsep rd hrd hrd4 hrdc hprem hθ
  obtain ⟨DP, C, hact⟩ := @hP' K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W hconn g δn n B oM S r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26
    c27 c28 c29 c30 c31 c32 c33 c34 c35 c36
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    f1 f2 f3 f4 f5 f6 hθ0 h1 hsep
  exact ⟨DP, C, hact, C.rowAll (K := K) (A := A) (β := β)
      (βd := βd) (εN := εN) (Λ := Λ) (w := w) (Δ := Δ) (σs := σs) (σc := σc)
      (μ := μ) (b := b) (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc) (βc := βc)
      (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ) (εr := εr) (e := e) (T := T) (V := V)
      (vs := vs) (ζ := ζ) (Λz := Λz) (θ := θ) (W := W) (g := g) (δn := δn) (n := n)
      (B := B) (oM := oM) (S := S) (Γ := Γ) (Sg := Sg) (eg := eg) (DP := DP)
      (Kj := Kj) (Ξ := Ξ) (c := c) (cw := cw)
      (bcut := boundaryChainCutoffConst) (bder := boundaryDerivBound)
      (κ := cutoffKappa) (cadj := cadj) (rd := rd) hrd hprem, C.boundary_marker_row (K := K) (A := A) (β := β)
      (βd := βd) (εN := εN) (Λ := Λ) (w := w) (Δ := Δ) (σs := σs) (σc := σc)
      (μ := μ) (b := b) (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc) (βc := βc)
      (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ) (εr := εr) (e := e) (T := T) (V := V)
      (vs := vs) (ζ := ζ) (Λz := Λz) (θ := θ) (W := W) (g := g) (δn := δn) (n := n)
      (B := B) (oM := oM) (S := S) (Γ := Γ) (Sg := Sg) (eg := eg) (DP := DP)
      (Kj := Kj) (Ξ := Ξ) (c := c) (cw := cw)
      (bcut := boundaryChainCutoffConst) (bder := boundaryDerivBound)
      (κ := cutoffKappa) (cadj := cadj) (rd := rd) hrd hrd4 hprem hθ,
    C.cusp_core_row (K := K) (A := A) (β := β)
      (βd := βd) (εN := εN) (Λ := Λ) (w := w) (Δ := Δ) (σs := σs) (σc := σc)
      (μ := μ) (b := b) (s := s) (b' := b') (s' := s') (ε := ε) (γc := γc) (βc := βc)
      (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ) (εr := εr) (e := e) (T := T) (V := V)
      (vs := vs) (ζ := ζ) (Λz := Λz) (θ := θ) (W := W) (g := g) (δn := δn) (n := n)
      (B := B) (oM := oM) (S := S) (Γ := Γ) (Sg := Sg) (eg := eg) (DP := DP)
      (Kj := Kj) (Ξ := Ξ) (c := c) (cw := cw)
      (bcut := boundaryChainCutoffConst) (bder := boundaryDerivBound)
      (κ := cutoffKappa) (cadj := cadj) (rd := rd) hrd hrd4 hrdc hprem hθ⟩

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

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

theorem fibration_row
    (hA4 : ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs ∧
      ((∀ i : Fin S.boundaryCollar.cusp.count,
      ContMDiff W.model 𝓘(ℝ, ℝ × ℝ) ∞ (S.boundaryCollar.block i) ∧
        (∀ x, (S.boundaryCollar.block i x).1 = S.boundaryCollar.height i x * (S.boundaryCollar.block i x).2 ∧
          (S.boundaryCollar.block i x).2 = S.boundaryCollar.cutoff i x) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) =
            boundaryProfile (S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p))) ∧
        (∀ x, S.boundaryCollar.cutoff i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, S.boundaryCollar.block i x ≠ 0 → 20 < S.boundaryCollar.height i x ∧ S.boundaryCollar.height i x < 90) ∧
        (∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
          S.boundaryCollar.height i ((S.boundaryCollar.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 80 →
            S.boundaryCollar.cutoff i ((S.boundaryCollar.cusp.collar i).toFun p) = 1) ∧
        tsupport (S.boundaryCollar.block i) ⊆ (S.boundaryCollar.cusp.collar i).toFun ''
          {p : CuspHalfSpace | 20 - cuspTolerance (β 1) βd εN ≤ p.2.val 0 ∧
            p.2.val 0 ≤ 90 + cuspTolerance (β 1) βd εN}) ∧
    ((∀ k : Fin 4, ContMDiff W.model
        𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ (C.toChain.stage k)) ∧
      (∀ (k : Fin 3) (p : W.Carrier),
        ‖C.toChain.stage k.succ p - S.boundaryOriginalMap p‖ < c k * S.rho p) ∧
      (∀ k : Fin 3, ∃ Hd : ℝ, Hd < c k ∧ ∀ (p : W.Carrier) (v : TangentSpace W.model p),
        ‖mvfderiv W.model (C.toChain.stage k.succ) p v -
            mvfderiv W.model S.boundaryOriginalMap p v‖ ≤ Hd * Real.sqrt (g.inner p v v)) ∧
      (∀ y ∈ Bs.base 0, Nonempty (Bs.fibre 0 y ≃ₜ Circle)) ∧
      (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
      (∀ y ∈ Bs.base 1, ∃ ed : Bs.fibre 1 y ≃ₜ ClosedCell 2,
        Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) =
          Bs.fibre 1 y ∩ {p | C.toChain.heightRatio p = 4 * Δ})) ∧
    (((∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
      augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
        S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
    (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ‖S.boundaryBlockCLM i (C.toChain.stage k p) -
          S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ < 20 * c 2 * rd) ∧
    ∀ (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier),
      ∀ z ∈ segment ℝ (S.boundaryOriginalMap p) (C.toChain.E p),
      ‖S.boundaryBlockCLM i z - S.boundaryBlockCLM i (S.boundaryOriginalMap p)‖ <
        20 * c 2 * rd) ∧
    (∀ (i : Fin S.boundaryCollar.cusp.count), ∀ x ∈ S.boundaryCollar.toBoundaryCollar.collarBand i,
      38 ≤ S.boundaryCollar.toBoundaryCollar.height i x →
      S.boundaryCollar.toBoundaryCollar.height i x ≤ 42 →
      ∀ v : TangentSpace W.model x,
        |mvfderiv W.model (fun y => chainBoundaryU C.toChain.E i y -
            S.boundaryCollar.toBoundaryCollar.height i y) x v| ≤
          c 2 * Real.sqrt (g.inner x v v))) ∧
    (∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i) ∧
      BoundaryCollar.BoundaryGeometricOutput S.boundaryCollar.toBoundaryCollar
        (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E)
        S.toBoundarySupplyCore.zeroBall ) := by
  obtain ⟨Bs, WF⟩ := hA4
  exact ⟨Bs, WF, C.boundary_collar_certificate WF hrd hrd4 hrdc hprem hθ⟩

end BoundaryStageChainWithBounds

theorem bcg_rows_headline (Kj : ℕ) {cadj ν : ℝ} (hcadj : 0 < cadj)
    (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ),
      BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
      0 < ηc ∧ 0 < θt ∧ θt < 1 ∧
      ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
      ∃ η₁ θs Lc η₀ : ℝ, 0 < η₁ ∧ 0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
          Λz θ W g δn n B oM),
        0 ≤ Λ → 0 < Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 →
        0 < b → e ≤ 1 / 10 → 1 ≤ Δ → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        σs ∈ Icc (0 : ℝ) 1 → σc ∈ Icc (0 : ℝ) 1 → γc ∈ Icc (0 : ℝ) 1 → εr ∈ Icc (0 : ℝ) 1 →
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
        b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
        ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg 0 / 2 →
        0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax →
        σc ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / 2 / (20 * egpGraphConst) / 100 →
        0 < σs → σs ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg 1 / 2 / (20 * egpGraphConst) / 100 → 0 < ζ →
        ζ ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ →
        σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
        0 ≤ θ → (∀ j, 16 * bmConst * θ ≤ eg j) →
        S.SeparatedCollarZero →
        ∀ {rd : ℝ}, 0 < rd → rd < 1 / 10000 → 20 * (c 2 + 1) * rd < 1 / 1000000 →
        1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2 →
        θ < 1 / 100 →
        ∃ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
          ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
              boundaryDerivBound cutoffKappa cadj,
            (∀ st, ∃ O, C.toChain.slot st = .active O) ∧
            (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count) (p : W.Carrier), 20 * rd < S.rho p →
              augmentedBoundaryCoord i (C.toChain.stage k p) = (0, 0) ∧
                S.boundaryCollar.toBoundaryCollar.block i p = (0, 0)) ∧
            (∀ (k : Fin 4) (i : Fin S.boundaryCollar.cusp.count),
              ∀ p ∈ S.boundaryCollar.toBoundaryCollar.safeBand i,
                (augmentedBoundaryCoord i (C.toChain.stage k p)).2 = 1) ∧
            ∀ i : Fin S.boundaryCollar.cusp.count,
              frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i := by
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, hval, σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, hP⟩ :=
    exists_stageChain_of_boundarySupply Kj hcadj hν hν1
  refine ⟨Ξ, Γ, Sg, eg, c, cw, hval, σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1,
    fun β₂ hβ₂ hβ₂' Δ hΔ => ?_⟩
  obtain ⟨η₁, θs, Lc, η₀, hη₁, hθs, hθs1, hLc, hη₀, hP'⟩ := hP β₂ hβ₂ hβ₂' Δ hΔ
  refine ⟨η₁, θs, Lc, η₀, hη₁, hθs, hθs1, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26
    c27 c28 c29 c30 c31 c32 c33 c34 c35 c36
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    f1 f2 f3 f4 f5 f6 hθ0 h1 hsep rd hrd hrd4 hrdc hprem hθ
  obtain ⟨DP, C, hact⟩ := hP' S r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26
    c27 c28 c29 c30 c31 c32 c33 c34 c35 c36
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    f1 f2 f3 f4 f5 f6 hθ0 h1 hsep
  exact ⟨DP, C, hact, (C.rowAll hrd hprem).1.1, (C.boundary_marker_row hrd hrd4 hprem hθ).1,
    fun i => ((C.cusp_core_row hrd hrd4 hrdc hprem hθ).1.1 i).relative_frontier_eq⟩

end DifferentialGeometry.Geometry.Collapse
