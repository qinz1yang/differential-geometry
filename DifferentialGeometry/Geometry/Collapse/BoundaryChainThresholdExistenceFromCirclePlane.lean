module

public import DifferentialGeometry.Geometry.Collapse.BoundaryEdgePlaneModelExistence
public import DifferentialGeometry.Analysis.Logic.Dite
public import DifferentialGeometry.Geometry.Collapse.BoundarySlimPlaneModelExistence
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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

end
end


set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

open Classical in
theorem exists_validBoundaryChainThresholds_of_circlePort
    (hport : ∀ {ν Γ sg eg : ℝ}, 0 < Γ → Γ < 1 → 0 < sg → sg < Γ / 200 →
      sg < Γ ^ 3 / (100 * tcpGraphConst) → 0 < eg → eg < 1 / 100 → eg < Γ * sg / 100 →
      0 < ν → ν < 1 →
      ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ ∃ η₂ γ₀ ηc θt : ℝ, 0 < η₂ ∧ 0 < γ₀ ∧
      0 < ηc ∧ 0 < θt ∧ θt < 1 ∧ ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn}
        {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
          θ W g δn n B oM),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc →
        b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ →
        ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg →
        0 < Δ → 100 * Δ * Λ ≤ 1 / 100 → 0 ≤ V → 0 < β 1 → 0 < b → e ≤ 1 / 10 →
        S.SeparatedCollarZero →
        letI := inducedMetricSpace S.completion.metric
        ∃ (Ψ : W.pieceInterior ⊤ → ℝ² → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
          (Kint : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ]
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²))
          (Pc : W.pieceInterior ⊤ → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²) →L[ℝ] ℝ²)
          (rpre : (actualSlots S).stageCloudEnlarged 0 → W.pieceInterior ⊤)
          (pre : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤)
          (ref : (actualSlots S).stageCloud 0 → W.pieceInterior ⊤),
        (∀ a ∈ S.stageCentres 0, ContDiff ℝ 2 (Kint a ∘ Ψ a) ∧ ∀ u,
          ‖fderiv ℝ (Kint a ∘ Ψ a) u‖ ≤ tcpGraphConst ∧ ‖fderiv ℝ (fderiv ℝ (Kint a ∘ Ψ a)) u‖ ≤
            tcpGraphConst) ∧
        (∀ a ∈ S.stageCentres 0, (∀ z, ‖Pc a z‖ ≤ ‖z‖) ∧ (∀ u, Pc a ((Kint a ∘ Ψ a) u) = u) ∧
          ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧ ‖S.circleEta a x‖ ≤ 8) →
            Pc a ((S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x)) =
              S.circleEta a x) ∧
        (∀ a ∈ S.stageCentres 0, ∀ u,
          DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) ((Kint a ∘ Ψ a) u) = (Kint a ∘ Ψ a) u) ∧
        (∀ a ∈ S.stageCentres 0, ∀ x : W.pieceInterior ⊤, (dist x a < 200 * S.rho a ∧
          ‖S.circleEta a x‖ ≤ 8) →
          ‖(S.rho a)⁻¹ • DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn x) -
              (Kint a ∘ Ψ a) (S.circleEta a x)‖ < eg ∧
          ∀ w : TangentSpace 𝓘(ℝ, E3) x,
            ‖(S.rho a)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                (fun y => DifferentialGeometry.Geometry.Metric.blockRestrict (S.stageTags 0) (S.interiorMapOn y)) x w -
                fderiv ℝ (Kint a ∘ Ψ a) (S.circleEta a x) (mvfderiv 𝓘(ℝ, E3) (S.circleEta
                  a) x w)‖ ≤
              eg * Real.sqrt ((S.rho a)⁻¹ ^ 2 * S.completion.metric.inner x w w)) ∧
        (∀ x, (actualSlots S).stageProj 0 (S.boundaryOriginalMap (rpre x).val) = x.1) ∧
        (∀ x, ref x ∈ S.stageCentres 0 ∧ (dist (pre x) (ref x) < 200 * S.rho (ref x) ∧
          ‖S.circleEta (ref x) (pre x)‖ ≤ 7) ∧
          dist (pre x) (ref x) < boundaryStageDomain Δ 0 * S.rho (ref x) ∧
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap (pre x).val) = x.1) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0),
          ∀ y ∈ (actualSlots S).stageCloudEnlarged 0,
            ‖augIntProjCLM (y - x)‖ ≤ sg * S.rho (ref ⟨x, hx⟩) / Γ →
            ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧
              ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧
              dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
              (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = y) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ u : ℝ²,
          ‖u - S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)‖ ≤ 2 * sg / Γ →
          ∃ q : W.pieceInterior ⊤, (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧
            ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤ 8) ∧
            dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
            S.circleEta (ref ⟨x, hx⟩) q = u ∧
            (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
              (actualSlots S).stageCloudEnlarged 0) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
          (dist q (ref ⟨x, hx⟩) < 200 * S.rho (ref ⟨x, hx⟩) ∧ ‖S.circleEta (ref ⟨x, hx⟩) q‖ ≤
            8) ∧ dist q (ref ⟨x, hx⟩) < boundaryStageDomain Δ 0 * S.rho (ref ⟨x, hx⟩) ∧
            S.circleEta (ref ⟨x, hx⟩) q = S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) ∧
        (∀ x (hx : x ∈ (actualSlots S).stageCloud 0), ∀ q : W.pieceInterior ⊤,
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) = x →
          ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
            ∀ v : ℝ², ((fderiv ℝ (Kint (ref ⟨x, hx⟩) ∘ Ψ (ref ⟨x, hx⟩))
              (S.circleEta (ref ⟨x, hx⟩) (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0) ∧
        (∀ a ∈ S.stageCentres 0, ∀ m : S.MarkerIdx,
          S.rho (S.markerCentre m) ≤ smallBlockFactor 0 * S.rho a →
          ∀ u, (Kint a ∘ Ψ a) u (S.markerTag m) = 0) ∧
        (∀ εc σ' : ℝ, 0 < εc → 0 ≤ σ' → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
          (m : S.MarkerIdx), S.markerStage m = 0 → ∀ p ∈ S.markerCore7 m,
          ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
            (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots
              S).stageCloudEnlarged 0
                then rpre ⟨y, hyT⟩ else x₀))) ∩
              ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
                (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                    (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
                  then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
            S.markerCLM m y = S.rho (S.markerCentre m) ∧
            ∀ v : ℝ², ((fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
              (S.circleEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.markerTag m)).snd = 0) ∧
        (∀ εc σ' : ℝ, 0 < εc → σ' ≤ εc / 10000 → ∀ (x₀ : W.pieceInterior ⊤)
          (k : S.ZeroIdx) (p : W.pieceInterior ⊤),
          (actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val) ∈
            (actualSlots S).stageCloud 0 →
          200 * S.zeroRadius k / T < S.rho p →
          ∀ y (hy : y ∈ (actualSlots S).stageCloud 0),
            (closedBall y (80 * εc⁻¹ * (σ' * S.rho (if hyT : y ∈ (actualSlots
              S).stageCloudEnlarged 0
                then rpre ⟨y, hyT⟩ else x₀))) ∩
              ball ((actualSlots S).stageProj 0 (S.boundaryOriginalMap p.val))
                (8 * εc⁻¹ * (σ' * S.rho (if hpT : (actualSlots S).stageProj 0
                    (S.boundaryOriginalMap p.val) ∈ (actualSlots S).stageCloudEnlarged 0
                  then rpre ⟨_, hpT⟩ else x₀)))).Nonempty →
            S.zeroBlockCLM k y = 0 ∧
            ∀ v : ℝ², (fderiv ℝ (Kint (ref ⟨y, hy⟩) ∘ Ψ (ref ⟨y, hy⟩))
              (S.circleEta (ref ⟨y, hy⟩) (pre ⟨y, hy⟩)) v) (S.zeroTag k) = 0) ∧
        (∀ a ∈ S.stageCentres 0, ∀ u v : ℝ²,
          ((fderiv ℝ (Kint a ∘ Ψ a) u v) S.scaleTag).snd = 0))
    {ν : ℝ} {Γ Sg eg : Fin 3 → ℝ} (hΓ : ∀ j, 0 < Γ j) (hΓ1 : ∀ j, Γ j < 1)
    (hsg : ∀ j, 0 < Sg j) (hsgΓ : ∀ j, Sg j < Γ j / 250)
    (hsgC0 : Sg 0 < Γ 0 ^ 3 / (125 * (tcpGraphConst + 2 * bmConst)))
    (hsgC1 : Sg 1 < Γ 1 ^ 3 / (125 * (egpGraphConst + 2 * bmConst)))
    (hsgC2 : Sg 2 < Γ 2 ^ 3 / (125 * (sgpGraphBound + 2 * bmConst)))
    (heg : ∀ j, 0 < eg j) (heg1 : ∀ j, eg j < 1 / 100) (hegΓ : ∀ j, eg j < Γ j * Sg j / 100)
    (hν : 0 < ν) (hν3 : 3 * ν ≤ threeSplittingExclusionThreshold.{0, 0}) :
    ∃ χ : BoundaryChainThresholds, χ.ν = ν ∧ validBoundaryChainThresholds Γ Sg eg χ := by
  have hthr1 := threeSplittingExclusionThreshold_lt.{0, 0}
  have hν1 : ν < 1 := by linarith
  have hP0 : 0 < 16 * bmConst := by linarith [one_le_bmConst]
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, hC⟩ :=
    exists_boundaryCircleTable_of_port hport (hΓ 0) (hΓ1 0) (hsg 0) (hsgΓ 0) hsgC0 (heg 0)
      (heg1 0) (hegΓ 0) hν hν1
  clear hport
  have hEdge : ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ → _ := fun β₂ h1 h2 Δ h3 =>
    exists_boundaryEdgeTable (hΓ 1) (hΓ1 1) (hsg 1) (hsgΓ 1) hsgC1 (heg 1) (heg1 1)
      (hegΓ 1) β₂ h1 h2 Δ h3
  have hSlim : ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∀ Δ : ℝ, 1200 ≤ Δ → _ := fun β₂ h1 h2 Δ h3 =>
    exists_boundarySlimTable (hΓ 2) (hΓ1 2) (hsg 2) (hsgΓ 2) hsgC2 (heg 2) (heg1 2)
      (hegΓ 2) β₂ h1 (h2.trans (by norm_num)) Δ h3
  choose η₁ hη₁ hCΔ using hC
  choose Lc₁ η₀₁ _hLc₁ hη₀₁ hE using hEdge
  choose θs hθs _hθs1 Lc₂ η₀₂ _hLc₂ hη₀₂ hS using hSlim
  let Cβ : ℝ → ℝ → Prop := fun β₂ Δ => 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 1200 ≤ Δ
  let χ : BoundaryChainThresholds :=
    { ν := ν
      eg := fun j => eg j / 2
      σ := σ
      η₂ := η₂
      γ₀ := γ₀
      ηc := ηc
      θt := θt
      ϑ₀ := min (eg 0) (min (eg 1) (eg 2)) / (16 * bmConst)
      η₁ := fun β₂ Δ => if h : Cβ β₂ Δ then η₁ Δ h.2.2 else 1
      Lc₁ := fun β₂ Δ => if h : Cβ β₂ Δ then Lc₁ β₂ h.1 h.2.1 Δ h.2.2 else 1
      η₀₁ := fun β₂ Δ => if h : Cβ β₂ Δ then η₀₁ β₂ h.1 h.2.1 Δ h.2.2 else 1
      θs := fun β₂ Δ => if h : Cβ β₂ Δ then θs β₂ h.1 h.2.1 Δ h.2.2 else 1
      Lc₂ := fun β₂ Δ => if h : Cβ β₂ Δ then Lc₂ β₂ h.1 h.2.1 Δ h.2.2 else 1
      η₀₂ := fun β₂ Δ => if h : Cβ β₂ Δ then η₀₂ β₂ h.1 h.2.1 Δ h.2.2 else 1
      ν_pos := hν
      three_ν_le := hν3
      eg_pos := fun j => half_pos (heg j)
      σ_pos := hσ
      η₂_pos := hη₂
      γ₀_pos := hγ₀
      ηc_pos := hηc
      θt_pos := hθt
      ϑ₀_pos := div_pos (lt_min (heg 0) (lt_min (heg 1) (heg 2))) hP0
      η₁_pos := fun β₂ Δ => DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (fun h => hη₁ Δ h.2.2) one_pos
      η₀₁_pos := fun β₂ Δ =>
        DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (fun h => hη₀₁ β₂ h.1 h.2.1 Δ h.2.2) one_pos
      θs_pos := fun β₂ Δ =>
        DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x) (fun h => hθs β₂ h.1 h.2.1 Δ h.2.2)
          one_pos
      η₀₂_pos := fun β₂ Δ =>
        DifferentialGeometry.Analysis.dite_mem_of_both (fun x => 0 < x)
          (fun h => hη₀₂ β₂ h.1 h.2.1 Δ h.2.2) one_pos }
  refine ⟨χ, rfl, fun j => rfl, ?_⟩
  intro β₂ hβ₂ hβ₂1 Δ hΔ K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W _
    g δn n B oM S hP hsep
  have hCβ : Cβ β₂ Δ := ⟨hβ₂, hβ₂1, hΔ⟩
  have e1 : χ.η₁ β₂ Δ = η₁ Δ hΔ := dite_eq_left hCβ
  have e2 : χ.Lc₁ β₂ Δ = Lc₁ β₂ hβ₂ hβ₂1 Δ hΔ := dite_eq_left hCβ
  have e3 : χ.η₀₁ β₂ Δ = η₀₁ β₂ hβ₂ hβ₂1 Δ hΔ := dite_eq_left hCβ
  have e4 : χ.θs β₂ Δ = θs β₂ hβ₂ hβ₂1 Δ hΔ := dite_eq_left hCβ
  have e5 : χ.Lc₂ β₂ Δ = Lc₂ β₂ hβ₂ hβ₂1 Δ hΔ := dite_eq_left hCβ
  have e6 : χ.η₀₂ β₂ Δ = η₀₂ β₂ hβ₂ hβ₂1 Δ hΔ := dite_eq_left hCβ
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
    f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8,
    d9, d10, d11⟩, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩, ⟨hΔ0, hΔΛ, hV, hβ1, hb, he⟩, hθ0,
    hθ⟩ := hP
  rw [e1] at f21 f22
  rw [e3] at d1 d3
  rw [e2] at d4
  rw [e6] at m2
  rw [e5] at m3
  rw [e4] at m4 m5 m6 m8
  have f4' : 10 ^ 6 * Δ * Λ < 1 / 10 ^ 5 := by
    have h := f4
    norm_num at h ⊢
    linarith only [h]
  have hθ' : θ ≤ min (eg 0) (min (eg 1) (eg 2)) / (16 * bmConst) := hθ
  have h16 : ∀ j, 16 * bmConst * θ ≤ eg j := by
    intro j
    have h1 : θ * (16 * bmConst) ≤ min (eg 0) (min (eg 1) (eg 2)) :=
      (le_div_iff₀ hP0).mp hθ'
    have hj : min (eg 0) (min (eg 1) (eg 2)) ≤ eg j := by
      fin_cases j
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨R₀, hR₀⟩ := hCΔ Δ hΔ S f1 f2 f3 f4' f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
    f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 hΔ0 hΔΛ hV hβ1 hb he hθ0 (h16 0) hsep
  obtain ⟨R₁, hR₁⟩ := hE β₂ hβ₂ hβ₂1 Δ hΔ S f1 f2 f3 f4' f6 f7 f29 d1 d2 d3 d4 f10 d5 d6 f23 d7 d8
    f26 d9 d10 d11 m1 hΔ0 hΔΛ hV hβ1 hb he hθ0 (h16 1) hsep
  obtain ⟨R₂, hR₂⟩ := hS β₂ hβ₂ hβ₂1 Δ hΔ S f1 f2 f3 f4' f6 f7 f29 m1 m2 m3
    f23 m4 m5 f26 m6 m7 m8 m9 hΔ0 hΔΛ hV hβ1 hb he hθ0 (h16 2) hsep
  exact ⟨{ separated := hsep, circle := R₀, edge := R₁, slim := R₂,
           circle_spec := hR₀, edge_spec := hR₁, slim_spec := hR₂ }⟩

end DifferentialGeometry.Geometry.Collapse
