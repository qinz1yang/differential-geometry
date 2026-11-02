import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopFoundations
import DifferentialGeometry.Geometry.Fibration.StageChain
import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopStageSlim
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FixtureC2.SphereLoopChartFamily

set_option autoImplicit false
noncomputable section
open Set Function Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete
attribute [local instance] loop
attribute [local instance] nezero_finrank_euclideanThree_LC87

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Stage

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable {Lmax τ γ : ℝ}

end Stage

attribute [local instance] instMetricNC14_FXC2

attribute [local instance] instChartedNC14_FXC2

attribute [local instance] instMetricCC14_FXC2

section OnLoop

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable (ℓ : LoopLen) {R : ℝ} (hR : 0 < R) {β : ℕ → ℝ} {D0 : ℝ}
  (hD0 : ∀ s s' : S2, sphereDist s s' ≤ D0) (hβ1 : 0 < β 1) (hβ1' : β 1 < 1)
  (hβ2 : β 2 ≤ 3 / 20) (hβ3 : β 3 ≤ 3 / 20) (hthin : β 1 / 2 + D0 / R ≤ 1 / 100)
  (hℓ : 8 * R / β 1 ≤ ℓ.1)
  {Δ σs vs : ℝ} {K : ℕ} (hΔ : 1 ≤ Δ) (hσs : 0 < σs) (hσs1 : σs ≤ 1 / 100) (hvs : 0 < vs)
  (hK : 5 ≤ K) (hR1 : 1 ≤ R) (hD00 : 0 ≤ D0) (z₀ : S2) {N : ℕ} (hN : ℓ.1 = N * (Δ * R))
  (hΔR : 2 * D0 ≤ Δ * R) (hβ0 : β 1 < slimBeta0 hR z₀ hΔ hσs hσs1 hvs hK)
  {Lam σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V ζ Λz : ℝ} (hbs : b + s ≤ 1 / 100)

include hR1 hD00 hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hN hΔR hβ0 hσs hσs1 hvs hK hbs in
theorem slim_centres_subset_stage_core_two {j : LoopC ℓ}
    (hj : j ∈ (sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections (Lam := Lam) (σc := σc) (μ := μ) (b' := b') (s' := s')
      (ε := ε) (γc := γc) (βc := βc) (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ) (εr := εr)
      (e := e) (T := T) (V := V) (ζ := ζ) (Λz := Λz) ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs
      hσs1 hvs hK hR1 hD00 z₀ hN hΔR hβ0 hbs).slim.centres) :
    j ∈ gafStageCore (sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections (Lam := Lam) (σc := σc) (μ := μ) (b' := b')
      (s' := s') (ε := ε) (γc := γc) (βc := βc) (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ)
      (εr := εr) (e := e) (T := T) (V := V) (ζ := ζ) (Λz := Λz) ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ
      hΔ hσs hσs1 hvs hK hR1 hD00 z₀ hN hΔR hβ0 hbs).toLocalChartFamily
      (sphereLoopChartFamilyWithZeroCurvatureAndEdgeSections (Lam := Lam) (σc := σc) (μ := μ) (b' := b') (s' := s') (ε := ε)
      (γc := γc) (βc := βc) (Lmax := Lmax) (τ := τ) (γ := γ) (δ := δ) (εr := εr) (e := e)
      (T := T) (V := V) (ζ := ζ) (Λz := Λz) ℓ hR hD0 hβ1 hβ1' hβ2 hβ3 hthin hℓ hΔ hσs hσs1 hvs
      hK hR1 hD00 z₀ hN hΔR hβ0 hbs).zero 2 := by
  exact (gafCloud_two_nonempty _ _ hj (by linarith)).1

end OnLoop

end DifferentialGeometry.Geometry.Collapse
