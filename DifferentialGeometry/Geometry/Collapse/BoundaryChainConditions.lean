module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData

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

def boundaryChainConditions (χ : BoundaryChainThresholds) (eg : Fin 3 → ℝ) (β₂ : ℝ)
    (β : ℕ → ℝ) (Λ μ τ Δ Lmax e T ε σc γ γc βc b s σs vs ζ εr Λz V θ : ℝ) : Prop :=
  (0 ≤ Λ ∧ μ ≤ 1 / 100 ∧ τ ≤ 1 / 100 ∧ 1000000 * Δ * Λ < 1 / 100000 ∧
    4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax ∧ e < 1 / 40 ∧ 1600 * (1000000 * Δ) ≤ T ∧ 0 ≤ ε ∧
    ε ≤ 1 ∧ 0 ≤ σc ∧ σc ≤ χ.θt ^ 2 / 1000 ∧ μ * Δ ≤ χ.θt / 100 ∧ 3 * χ.ν ≤ β 3 ∧ β 3 < 1 ∧
    3 * β 2 ≤ χ.σ ∧ β 2 ≤ χ.η₂ ∧ γ ≤ χ.γ₀ ∧ 0 < γc ∧ γc ≤ χ.γ₀ ∧ βc ≤ χ.ηc ∧ b ≤ χ.η₁ β₂ Δ ∧
    β 1 ≤ χ.η₁ β₂ Δ ∧ 0 < σs ∧ σs ≤ χ.θt ^ 2 / 1000 ∧ vs ≤ χ.θt / 100 ∧ 0 < ζ ∧
    ζ ≤ χ.θt ^ 2 / 1000 ∧ εr ≤ χ.θt / 100 ∧ 20 * Λz ≤ T ∧ χ.σ⁻¹ ≤ Lmax ∧
    1000 * tcpGraphConst * Δ * Λ < eg 0 / 2) ∧
  (b ≤ χ.η₀₁ β₂ Δ ∧ s < 1 / 1000000 ∧ β 1 ≤ χ.η₀₁ β₂ Δ ∧ χ.Lc₁ β₂ Δ ≤ Lmax ∧
    σc ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    μ * Δ < eg 1 / 2 / (20 * egpGraphConst) / 100 ∧
    σs ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧
    vs < eg 1 / 2 / (20 * egpGraphConst) / 100 ∧
    ζ ≤ (eg 1 / 2 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 ∧ ζ ≤ 1 / (1000 * (1000000 * Δ)) ∧
    εr < eg 1 / 2 / (20 * egpGraphConst) / (100 * (1000000 * Δ))) ∧
  (β 2 = β₂ ∧ β 1 ≤ χ.η₀₂ β₂ Δ ∧ χ.Lc₂ β₂ Δ ≤ Lmax ∧ σs < χ.θs β₂ Δ ^ 2 / 10 ^ 6 ∧
    vs < χ.θs β₂ Δ / 100 ∧ ζ < χ.θs β₂ Δ ^ 2 / 10 ^ 6 ∧ ζ < 1 / (100 * (1000000 * Δ)) ∧
    εr < χ.θs β₂ Δ / (100 * (1000000 * Δ)) ∧ 0 ≤ εr) ∧
  (0 < Δ ∧ 100 * Δ * Λ ≤ 1 / 100 ∧ 0 ≤ V ∧ 0 < β 1 ∧ 0 < b ∧ e ≤ 1 / 10) ∧
  (0 ≤ θ ∧ θ ≤ χ.ϑ₀)

def validBoundaryChainThresholds (Γ Sg eg : Fin 3 → ℝ) (χ : BoundaryChainThresholds) : Prop :=
  (∀ j, χ.eg j = eg j / 2) ∧
  ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ →
    ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
      {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
      {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
      {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
      {B : NearlyCuspidalBoundary W g K δn}
      {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
      (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
        θ W g δn n B oM),
      boundaryChainConditions χ eg β₂ β Λ μ τ Δ Lmax e T ε σc γ γc βc b s σs vs ζ εr Λz V θ →
      S.SeparatedCollarZero →
      Nonempty (BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg)

namespace BoundaryRegisterOverX

variable {Θ : BoundaryParameterThresholds} {χ : BoundaryChainThresholds}
  {E : BoundaryEarlyOverX Θ χ} {V : ℝ} (R : BoundaryRegisterOverX E V)

theorem boundaryChainConditions_of_register {eg : Fin 3 → ℝ} (hχeg : ∀ j, χ.eg j = eg j / 2) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ χ.ϑ₀) :
    boundaryChainConditions χ eg E.β₂ E.β E.Λ E.μ E.τ E.Δ R.Lmax E.e E.T E.ε E.σc E.γ E.γc E.βc
      E.b E.s E.σs E.vs E.ζ E.εr E.Λz V θ := by
  obtain ⟨-, hΔ0, -, -, hΔΛ, hV, hβ1, hb, he, -, -⟩ := R.register_block
  have htail : (0 < E.Δ ∧ 100 * E.Δ * E.Λ ≤ 1 / 100 ∧ 0 ≤ V ∧
      0 < E.β 1 ∧ 0 < E.b ∧ E.e ≤ 1 / 10) ∧ (0 ≤ θ ∧ θ ≤ χ.ϑ₀) :=
    ⟨⟨hΔ0, hΔΛ, hV, hβ1, hb, he⟩, hθ0, hθ⟩
  simpa only [boundaryChainConditions, and_assoc, hχeg] using
    And.intro R.chi_block htail

theorem nonempty_boundaryAugmentedPlaneModel {Γ Sg eg : Fin 3 → ℝ} (hv : validBoundaryChainThresholds Γ Sg eg χ)
    {K : ℕ} {A : ℝ → ℝ} {θ : ℝ} {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
    {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3} (hθ0 : 0 ≤ θ) (hθ : θ ≤ χ.ϑ₀)
    (S : BoundarySupply K A E.β R.βd R.εN E.Λ E.w E.Δ E.σs E.σc E.μ E.b E.s E.b' E.s' E.ε E.γc
      E.βc R.Lmax E.τ E.γ R.δlocal E.εr E.e E.T V E.vs E.ζ E.Λz θ W g δn n B oM)
    (hsep : S.SeparatedCollarZero) :
    Nonempty (BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg) :=
  hv.2 E.β₂ E.β₂_pos E.β₂_lt6 E.Δ
    ((by norm_num : (1200 : ℝ) ≤ 100000000).trans E.one_hundred_million_lt_delta.le) S
    (R.boundaryChainConditions_of_register hv.1 hθ0 hθ) hsep

end BoundaryRegisterOverX

end DifferentialGeometry.Geometry.Collapse
