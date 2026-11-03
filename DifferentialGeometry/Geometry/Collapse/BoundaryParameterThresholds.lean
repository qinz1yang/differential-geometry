module

public import DifferentialGeometry.Geometry.Fibration.WholeSupportCount
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure BdryParamsCollar where
  γ : ℝ
  βc : ℝ
  γc : ℝ

structure BdryParamsScale extends BdryParamsCollar where
  β₂ : ℝ
  Δ : ℝ

structure BdryParamsEdge extends BdryParamsScale where
  σc : ℝ
  ε : ℝ
  μ : ℝ
  τ : ℝ
  s : ℝ
  b' : ℝ
  s' : ℝ

structure BdryParamsLip extends BdryParamsEdge where
  σ : ℝ
  Λ : ℝ

structure BdryParamsVol extends BdryParamsLip where
  w : ℝ

structure BdryParamsSlim extends BdryParamsVol where
  b : ℝ
  σs : ℝ
  vs : ℝ

structure BdryParamsZero extends BdryParamsSlim where
  β : ℕ → ℝ
  ζ : ℝ
  cap : ℝ

structure BoundaryEarlyParams extends BdryParamsZero where
  T : ℝ
  e : ℝ

structure BoundaryParameterThresholds where
  δStar : ℝ
  a₂ : ℝ
  betaTwoUpperBound : ℝ → ℝ
  S0 : BdryParamsCollar → ℝ
  deltaLowerBound : BdryParamsCollar → ℝ
  T0 : BdryParamsScale → ℝ
  bScaleUpperBound : BdryParamsScale → ℝ
  sigmaEdgeUpperBound : BdryParamsEdge → ℝ
  bEdgeUpperBound : BdryParamsEdge → ℝ
  wUpperBound : BdryParamsLip → ℝ
  bVolumeUpperBound : BdryParamsVol → ℝ
  betaOneSlimUpperBound : BdryParamsSlim → ℝ
  epsilonRUpperBound : BdryParamsZero → ℝ
  DP : BdryParamsZero → ℝ
  lambdaZUpperBound : BdryParamsZero → ℝ
  δStar_pos : 0 < δStar
  a₂_pos : 0 < a₂
  betaTwoUpperBound_pos : ∀ γ, 0 < betaTwoUpperBound γ
  betaTwoUpperBound_le : ∀ γ, betaTwoUpperBound γ ≤ a₂
  S0_pos : ∀ p, 0 < S0 p
  deltaLowerBound_pos : ∀ p, 0 < deltaLowerBound p
  T0_pos : ∀ p, 0 < T0 p
  bScaleUpperBound_pos : ∀ p, 0 < bScaleUpperBound p
  sigmaEdgeUpperBound_pos : ∀ p, 0 < sigmaEdgeUpperBound p
  bEdgeUpperBound_pos : ∀ p, 0 < bEdgeUpperBound p
  wUpperBound_pos : ∀ p, 0 < wUpperBound p
  bVolumeUpperBound_pos : ∀ p, 0 < bVolumeUpperBound p
  betaOneSlimUpperBound_pos : ∀ p, 0 < betaOneSlimUpperBound p
  epsilonRUpperBound_pos : ∀ p, 0 < epsilonRUpperBound p
  epsilonRUpperBound_lt : ∀ p, epsilonRUpperBound p < 1 / 4
  epsilonRUpperBound_lt_cap : ∀ p : BdryParamsZero, 0 < p.cap → epsilonRUpperBound p < p.cap
  DP_pos : ∀ p, 0 < DP p
  lambdaZUpperBound_pos : ∀ p, 0 < lambdaZUpperBound p

structure BoundaryEarlyOver (Θ : BoundaryParameterThresholds) extends
    BoundaryEarlyParams where
  γ_pos : 0 < γ
  γ_lt : γ < 1 / 10
  βc_pos : 0 < βc
  βc_lt : βc < γc / 1000
  γc_pos : 0 < γc
  γc_lt : γc < 1 / 100
  β₂_pos : 0 < β₂
  β₂_le : β₂ ≤ Θ.betaTwoUpperBound γ
  β₂_lt : β₂ < 1 / 100
  Δ_gt : 100 / β₂ < Δ
  Δ_ge : Θ.deltaLowerBound toBdryParamsCollar ≤ Δ
  σc_pos : 0 < σc
  σc_le : σc ≤ Θ.S0 toBdryParamsCollar
  σc_lt : σc < 1
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 100
  μ_pos : 0 < μ
  μ_le : μ ≤ 1 / 1000000
  τ_pos : 0 < τ
  τ_le : τ ≤ Θ.T0 toBdryParamsScale
  τ_sqrt : 140 * Real.sqrt τ < ε ^ 2 / 20
  ε_le8 : ε ≤ 1 / 10 ^ 8
  μ_le8 : μ ≤ 1 / 10 ^ 8
  s_pos : 0 < s
  s_lt : s < 1 / 100
  s_lt_b' : s < b' / 100000
  s_lt_s' : s < s' / 100000
  b'_lt : b' < 1 / (1000000 * Δ)
  s'_lt : s' < 1 / (1000000 * Δ)
  b'_lt_τ : b' < τ * Δ / 1000000000
  s'_lt_τ : s' < τ * Δ / 1000000000
  σ_pos : 0 < σ
  σ_le_a₂ : σ ≤ Θ.a₂
  σ_le_thr : σ ≤ threeSplittingExclusionThreshold.{0, 0}
  σ_le_a₀ : σ ≤ Θ.sigmaEdgeUpperBound toBdryParamsEdge
  Λ_pos : 0 < Λ
  Λ_c1 : Δ * Λ * 2000000 ≤ 1 / 100
  Λ_c2 : Λ < 1 / (1000000 * Δ)
  Λ_c3 : 100 * Δ * Λ ≤ 1 / 1000000
  budget : 2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000
  Λ_c5 : Λ < s' / (100000000 * Δ ^ 2)
  Λ_c6 : 100 * Δ * Λ ≤ 1 / 10 ^ 8
  w_pos : 0 < w
  w_lt : w < Θ.wUpperBound toBdryParamsLip
  w_lt_pi : w < 4 * Real.pi / 3
  b_pos : 0 < b
  b_lt_s : b < s / 100000
  b_lt_bc₀ : b < Θ.bScaleUpperBound toBdryParamsScale
  b_lt_b₁ : b < Θ.bEdgeUpperBound toBdryParamsEdge
  b_inv : 100 * Δ < b⁻¹
  b_lt_bd₀ : b < Θ.bVolumeUpperBound toBdryParamsVol
  σs_pos : 0 < σs
  σs_le : σs ≤ 1 / 100
  vs_pos : 0 < vs
  β_two : β 2 = β₂
  β₁_pos : 0 < β 1
  β₁_lt_b₀ : β 1 < Θ.betaOneSlimUpperBound toBdryParamsSlim
  β₁_lt : β 1 < 1
  β_three : β 3 ≤ threeSplittingExclusionThreshold.{0, 0}
  β₁_lt_ζ : β 1 < ζ
  ζ_lt : ζ < 1
  cap_pos : 0 < cap
  T_pos : 0 < T
  T_ge : 20 * Θ.lambdaZUpperBound toBdryParamsZero ≤ T
  e_pos : 0 < e
  e_lt : e < 1 / 40
  ϑ : Fin 3 → ℝ
  ϑ_pos : ∀ j, 0 < ϑ j
  c₃ : ℝ
  c₃_nonneg : 0 ≤ c₃
  Pstar : ℝ
  one_le_Pstar : 1 ≤ Pstar
  N : ℕ
  N_ge : supportCountBound + 1 ≤ N
  w_lt_cap : w < boundaryVolumeCap
  vs_lt_ϑ : vs < ϑ 2 / 4

namespace BoundaryEarlyOver

variable {Θ : BoundaryParameterThresholds}

def εr (E : BoundaryEarlyOver Θ) : ℝ := Θ.epsilonRUpperBound E.toBdryParamsZero

def δ' (E : BoundaryEarlyOver Θ) : ℝ := Θ.DP E.toBdryParamsZero

def Λz (E : BoundaryEarlyOver Θ) : ℝ := Θ.lambdaZUpperBound E.toBdryParamsZero

def ϑmin (E : BoundaryEarlyOver Θ) : ℝ := min (E.ϑ 0) (min (E.ϑ 1) (E.ϑ 2))

theorem ϑmin_pos (E : BoundaryEarlyOver Θ) : 0 < E.ϑmin :=
  lt_min (E.ϑ_pos 0) (lt_min (E.ϑ_pos 1) (E.ϑ_pos 2))

theorem δ'_pos (E : BoundaryEarlyOver Θ) : 0 < E.δ' := Θ.DP_pos _

theorem εr_pos (E : BoundaryEarlyOver Θ) : 0 < E.εr := Θ.epsilonRUpperBound_pos _

theorem εr_lt_cap (E : BoundaryEarlyOver Θ) : E.εr < E.cap := Θ.epsilonRUpperBound_lt_cap _ E.cap_pos

theorem Δ_pos (E : BoundaryEarlyOver Θ) : 0 < E.Δ := by
  have h := E.Δ_gt
  have h0 : 0 < 100 / E.β₂ := div_pos (by norm_num) E.β₂_pos
  linarith

end BoundaryEarlyOver

structure BoundaryStandingSequence (K : ℕ) (A : ℝ → ℝ) (δStar : ℝ) where
  δ₀ : ℝ
  δ₀_pos : 0 < δ₀
  δ₀_le : δ₀ ≤ δStar
  W : ℕ → CompactCarrier.{0}
  conn : ∀ n, ConnectedSpace (W n).Carrier
  g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier
  B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))
  coll : ∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))
  der : ∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))

attribute [local instance] BoundaryStandingSequence.conn

theorem dite_mem_of_both {P : Prop} [Decidable P] {f : P → ℝ} {c : ℝ} (R : ℝ → Prop)
    (hf : ∀ h, R (f h)) (hc : R c) : R (if h : P then f h else c) := by
  by_cases h : P
  · rw [dite_eq_left h]
    exact hf h
  · rw [dite_eq_right h]
    exact hc

end DifferentialGeometry.Geometry.Collapse
