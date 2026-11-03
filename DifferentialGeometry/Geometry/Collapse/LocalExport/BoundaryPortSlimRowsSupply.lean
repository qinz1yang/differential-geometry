module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimZeroComparison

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

theorem BoundarySupplyCore.slimEta_eq_coord_of_mem {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
    {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
    {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
    {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
    (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
      W g δn n B oM) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    ∀ {i : W.pieceInterior ⊤} (hi : i ∈ S.family.slim.centres),
      S.slimEta i = (S.family.slim.centre i hi).coord := by
  intro i hi
  unfold Collapse.BoundarySupplyCore.slimEta
  rw [dite_eq_left hi]

theorem slim_value_supply {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
          ζ Λz W g δn n B oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        ∀ i ∈ S.family.slim.centres, ∀ j ∈ slimList S.family.slim i,
          ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
            ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * S.rho i), x ∈ ball j (1000000 * Δ * S.rho j) →
              |S.rho j / S.rho i * S.slimEta j x -
                (a * S.slimEta i x + S.rho j / S.rho i * slimRaw S.family.slim j i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := exists_slim_chart_derivative_comparison hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn n B oM S
    hβ2 hβ1 hLmax hΛ hLΛ hσs hσθ hvθ
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  intro i hi j hj
  have h := hrow (W.pieceInterior ⊤) S.completion.metric
    (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x) Λ
    β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz _ _ _ _
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hβ2 hβ1 hLmax hΛ hLΛ hσs hσθ hvθ i hi j hj
  refine h.elim fun a ha => ⟨a, ha.1, fun x hx hxj => ?_⟩
  exact (congrArg₂ (fun u v : ℝ =>
    |S.rho j / S.rho i * v -
      (a * u + S.rho j / S.rho i * slimRaw S.family.slim j i)| < θ)
    (congrFun (S.slimEta_eq_coord_of_mem hi) x)
    (congrFun (S.slimEta_eq_coord_of_mem hj.1) x)).mpr (ha.2.2.2.2 x hx hxj)

theorem zero_value_supply {Δ β₂ θ E : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hE : 0 < E) (hEθ : E < θ ^ 2 / 10 ^ 6) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
        {βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
        {g : SmoothRiemannianMetric W.model W.Carrier} {δn : ℝ} {n : ℕ}
        {B : NearlyCuspidalBoundary W g K δn} {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
        (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
          ζ Λz W g δn n B oM),
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ → 1000000 * Δ * Λ < 1 / 100000 →
        e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T →
        0 < σs → σs < θ ^ 2 / 10 ^ 6 → vs < θ / 100 →
        0 < ζ → ζ < θ ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θ / (100 * (1000000 * Δ)) →
        letI := inducedMetricSpace S.completion.metric
        letI := S.completion.complete
        letI := S.family.instMetricN
        letI := S.family.instChartedN
        letI := S.family.instMetricC
        ∀ i ∈ S.family.slim.centres, ∀ k (hk : k ∈ S.family.zero.centres),
          (tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
            ((S.family.zero.zero k hk).radial y)) ∩
              ball i (95 / 100 * (1000000 * Δ) * S.rho i)).Nonempty →
          ∃ a₀ : ℝ, (a₀ = 1 ∨ a₀ = -1) ∧ ∀ x ∈ ball i (95 / 100 * (1000000 * Δ) * S.rho i),
            |(S.family.zero.zero k hk).radius / S.rho i * (S.family.zero.zero k hk).radial x -
              (a₀ * S.slimEta i x + (S.family.zero.zero k hk).radius / S.rho i *
                (S.family.zero.zero k hk).radial i)| < θ := by
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := exists_zero_coordinate_comparison hΔ hβ₂ hβ₂1 hθ hθ1 hE hEθ
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro K A β βd εN Λ w σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz W _ g δn n B oM S
    hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ hζθ hζL hεr
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ := S.family.instMetricN
  let _ := S.family.instChartedN
  let _ := S.family.instMetricC
  intro i hi k hk hmeet
  have h := hrow (W.pieceInterior ⊤) S.completion.metric
    (inducedMetricSpace_hmetric S.completion.metric) (fun x => S.rho x) (fun x => S.rho_pos x) Λ
    β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz _ _ _ _
    S.family.toLocalChartFamilyWithRankBoundOn.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn hβ2 hβ1 hLmax hΛ hLΛ he hT hΛzT hσs hσθ hvθ hζ
    hζθ hζL hεr i hi k hk hmeet
  refine h.elim fun a₀ ha => ⟨a₀, ha.1, fun x hx => ?_⟩
  exact (congrArg (fun u : ℝ =>
    |(S.family.zero.zero k hk).radius / S.rho i * (S.family.zero.zero k hk).radial x -
      (a₀ * u + (S.family.zero.zero k hk).radius / S.rho i *
        (S.family.zero.zero k hk).radial i)| < θ)
    (congrFun (S.slimEta_eq_coord_of_mem hi) x)).mpr (ha.2.2.2 x hx)

end DifferentialGeometry.Geometry.Collapse
