module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreOnChain
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock

@[expose] public section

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

theorem collar_block_and_stage_exports {Bs : Bases C.toChain}
    (WF : WholeFiberSpec C.toChain Bs) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    (∀ i : Fin S.boundaryCollar.cusp.count,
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
        S.toBoundarySupplyCore.zeroBall :=
  ⟨fun i => collar_block S.boundaryCollar i,
    ⟨C.stage_smooth, C.stage_error_lt, C.stage_derivative_lt,
      WF.circle_fibre, WF.slim_fibre, WF.edge_fibre⟩,
    ⟨C.on_boundary_chain hrd hprem, C.derivative_on_boundary_chain⟩,
    C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ⟩

end BoundaryStageChainWithBounds

theorem row_of_mk (Kj : ℕ) {cadj : ℝ} (hcadj : 0 < cadj) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ), BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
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
        ∀ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
          ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
              boundaryDerivBound cutoffKappa cadj,
            (∀ st, ∃ O, C.toChain.slot st = .active O) ∧
            ∀ (Bs : Bases C.toChain), WholeFiberSpec C.toChain Bs →
              ∀ {rd : ℝ}, 0 < rd → rd < 1 / 10000 → 20 * (c 2 + 1) * rd < 1 / 1000000 →
              1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2 →
              θ < 1 / 100 →
                (∀ y ∈ Bs.base 2, Nonempty (Bs.fibre 2 y ≃ₜ Metric.sphere (0 : E3) 1) ∨
                  Nonempty (Bs.fibre 2 y ≃ₜ Circle × Circle)) ∧
                ∀ i, S.boundaryCollar.toBoundaryCollar.BoundaryCuspCoreComponent
                  (chainBoundaryU C.toChain.E) (chainBoundaryV C.toChain.E) i := by
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, hval, -, -, -, h⟩ := exists_stageChainWithBounds Kj hcadj
  refine ⟨Ξ, Γ, Sg, eg, c, cw, hval, ?_⟩
  intro K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _ g δn n B oM S
    hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hΔ1 hLΛ hLmax he40 hT hσs hσc hγc hεr DP
  obtain ⟨C, hact⟩ := h S hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hΔ1 hLΛ hLmax he40 hT hσs hσc hγc hεr DP
  refine ⟨C, hact, fun Bs WF rd hrd hrd4 hrdc hprem hθ => ?_⟩
  have hrow := C.collar_block_and_stage_exports WF hrd hrd4 hrdc hprem hθ
  exact ⟨hrow.2.1.2.2.2.2.1, hrow.2.2.2.1⟩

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

theorem exists_chain_with_boundary_row
    (h : Nonempty (BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj))
    (hA4 : ∀ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ∃ Bs : Bases C.toChain, WholeFiberSpec C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj,
      ∃ Bs : Bases C.toChain, WholeFiberSpec C.toChain Bs ∧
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
  obtain ⟨C⟩ := h
  obtain ⟨Bs, WF⟩ := hA4 C
  exact ⟨C, Bs, WF, C.collar_block_and_stage_exports WF hrd hrd4 hrdc hprem hθ⟩

end DifferentialGeometry.Geometry.Collapse
