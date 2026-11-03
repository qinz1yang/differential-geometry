module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimBaseCuspRatio
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimBaseCuspEquation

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

theorem exists_cuspFront_fibre_and_baseDomain_sublevel {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (i : Fin S.boundaryCollar.cusp.count)
    (hX : (C.toChain.cuspFront i ∩ Bs.source 2).Nonempty) :
    ∃ y₀ ∈ Bs.base 2, C.toChain.cuspFront i = Bs.fibre 2 y₀ ∧
      cuspRatioBase i y₀ = 0 ∧
      (∃ O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧
        y₀ ∈ O ∧ ∀ y ∈ Bs.base 2 ∩ O, (y ∈ Bs.slimBaseDomain ↔ 0 ≤ cuspBaseCLM i y)) ∧
      ∃ σ : EuclideanSpace ℝ (Fin 1) →
          BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count),
        σ 0 = y₀ ∧ ContDiff ℝ ∞ σ ∧ (∃ O, IsOpen O ∧ range σ = Bs.base 2 ∩ O) ∧
        fderiv ℝ (cuspRatioBase i ∘ σ) 0 ≠ 0 := by
  obtain ⟨y₀, hy₀, hH, -, O, hO, hy₀O, hD⟩ :=
    C.slimBaseDomain_cuspEquation WF Z hrd hrd4 hrdc hprem hθ i hX
  obtain ⟨p, hp, hpX⟩ := hX
  have hpy : C.toChain.stageMap 2 p = y₀ := by
    have h : p ∈ Bs.fibre 2 y₀ := hH ▸ hp
    exact h.2
  obtain ⟨σ, hσ0, hσs, -, -, hσO, hne⟩ :=
    C.cuspRatio_baseChart WF hrd hrd4 hrdc hprem hθ i hp hpX
  have hfr : (9 / 10 : ℝ) ≤ chainBoundaryV C.toChain.E i p ∧
      chainBoundaryU C.toChain.E i p = 40 * chainBoundaryV C.toChain.E i p := hp
  have hzero : cuspRatioBase i y₀ = 0 := by
    rw [← hpy, cuspRatioBase_stageMap C.toChain 2 i p, hfr.2,
      mul_div_assoc, div_self (by linarith [hfr.1]), mul_one, sub_self]
  exact ⟨y₀, hy₀, hH, hzero, ⟨O, hO, hy₀O, hD⟩, σ, hσ0.trans hpy, hσs, hσO, hne⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
