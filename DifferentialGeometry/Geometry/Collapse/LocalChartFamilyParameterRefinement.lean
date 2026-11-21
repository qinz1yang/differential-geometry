module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterBounds

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure LocalChartFamilyTolerances where
  γT : ℝ
  θs : ℝ
  θe : ℝ
  θ2 : ℝ
  Cρ : ℝ
  e₁ : ℝ
  C₁ : ℝ
  γT_pos : 0 < γT
  γT_le : γT ≤ 1
  θs_pos : 0 < θs
  θs_lt : θs < 1
  θe_pos : 0 < θe
  θe_lt : θe < 1
  θ2_pos : 0 < θ2
  θ2_lt : θ2 < 1
  Cρ_pos : 0 < Cρ
  e₁_pos : 0 < e₁
  C₁_pos : 0 < C₁

structure LocalChartFamilyCircleParameters extends LocalChartFamilyTolerances where
  a₂ : ℝ
  γ : ℝ
  β₀ : ℝ
  a₂_pos : 0 < a₂
  γ_pos : 0 < γ
  γ_lt : γ < 1 / 10
  γ_le_γT : γ ≤ γT / 20
  β₀_pos : 0 < β₀
  β₀_le : β₀ ≤ a₂

structure LocalChartFamilyCollarParameters extends LocalChartFamilyCircleParameters where
  βc : ℝ
  γc : ℝ
  σ₀ : ℝ
  Δ₀ : ℝ
  βc_pos : 0 < βc
  βc_lt : βc < γc / 1000
  γc_pos : 0 < γc
  γc_lt : γc < 1 / 100
  σ₀_pos : 0 < σ₀
  Δ₀_pos : 0 < Δ₀

structure LocalChartFamilyExclusionParameters extends LocalChartFamilyCollarParameters where
  β₂ : ℝ
  β₂_pos : 0 < β₂
  β₂_le : β₂ ≤ β₀
  β₂_lt : β₂ < 1 / 100
  β₂_le7 : β₂ ≤ 1 / 10000000
  β₂_le_γT : β₂ ≤ γT / 20

structure LocalChartFamilyScaleParameters extends LocalChartFamilyExclusionParameters where
  Δ : ℝ
  τ₀ : ℝ
  bc₀ : ℝ
  Δ_gt : 100 / β₂ < Δ
  Δ₀_le : Δ₀ ≤ Δ
  Δ_gt6 : 1000000 < Δ
  Δ_root : 504000 * (4000 / γc) ^ 2 < Δ
  τ₀_pos : 0 < τ₀
  bc₀_pos : 0 < bc₀

structure LocalChartFamilyEdgeParameters extends LocalChartFamilyScaleParameters where
  σc : ℝ
  ε : ℝ
  μ : ℝ
  τ : ℝ
  s : ℝ
  b' : ℝ
  s' : ℝ
  a₀ : ℝ
  b₁ : ℝ
  σ : ℝ
  σc_pos : 0 < σc
  σc_le : σc ≤ σ₀
  σc_lt : σc < 1
  ε_pos : 0 < ε
  ε_lt : ε < 1 / 100
  μ_pos : 0 < μ
  μ_le : μ ≤ 1 / 1000000
  τ_pos : 0 < τ
  τ_le : τ ≤ τ₀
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
  a₀_pos : 0 < a₀
  b₁_pos : 0 < b₁
  σ_pos : 0 < σ
  σ_le_a₂ : σ ≤ a₂
  σ_le_thr : σ ≤ threeSplittingExclusionThreshold.{0, 0}
  σ_le_a₀ : σ ≤ a₀
  sigma_c_le_one_over_ten_pow_ten : σc ≤ 1 / 10 ^ 10
  tau_le_one_over_ten_pow_thirty : τ ≤ 1 / 10 ^ 30
  ε_root : ε < γc / 8000
  τ_root : τ < (γc / 4000) ^ 2 / 3780
  τ_ε : τ < (ε ^ 2 / 2800) ^ 2
  μ_lt8 : μ < 1 / 10 ^ 8
  τ_lt8 : τ < 1 / 10 ^ 8
  τΔ_lt : 4 * τ * Δ < β₂
  b'_lt8 : b' < 1 / 10 ^ 8
  s'_lt8 : s' < 1 / 10 ^ 8
  s_lt6 : s < 1 / 10 ^ 6

structure LocalChartFamilyLipschitzParameters extends LocalChartFamilyEdgeParameters where
  Λ : ℝ
  w₀ : ℝ
  Λ_pos : 0 < Λ
  Λ_c1 : Δ * Λ * 2000000 ≤ 1 / 100
  Λ_c2 : Λ < 1 / (1000000 * Δ)
  Λ_c3 : 100 * Δ * Λ ≤ 1 / 1000000
  budget : 2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000
  Λ_c5 : Λ < s' / (100000000 * Δ ^ 2)
  Λ_c6 : 100 * Δ * Λ ≤ 1 / 10 ^ 8
  Λ_root : Λ < γc / (1200000 * Δ)
  LΛ_lt : 1000000 * Δ * Λ < 1 / 100000
  ΔΛ_lt8 : 100 * Δ * Λ < 1 / 10 ^ 8
  CρΔΛ_lt : Cρ * Δ * Λ < 1 / 1000000
  ΔΛ_lt_e₁ : Δ * Λ < e₁ / (1000 * C₁)
  ΔΛ_lt_one : 200000000 * Δ * Λ < 1
  w₀_pos : 0 < w₀

structure LocalChartFamilyVolumeParameters extends LocalChartFamilyLipschitzParameters where
  w : ℝ
  bd₀ : ℝ
  w_pos : 0 < w
  w_lt : w < w₀
  w_lt_pi : w < 4 * Real.pi / 3
  bd₀_pos : 0 < bd₀

structure LocalChartFamilySplitParameters extends LocalChartFamilyVolumeParameters where
  b : ℝ
  b_pos : 0 < b
  b_lt_s : b < s / 100000
  b_lt_bc₀ : b < bc₀
  b_lt_b₁ : b < b₁
  b_inv : 100 * Δ < b⁻¹
  b_lt_bd₀ : b < bd₀
  b_lt6 : b < 1 / 10 ^ 6

structure LocalChartFamilySlimParameters extends LocalChartFamilySplitParameters where
  σs : ℝ
  vs : ℝ
  b₀ : ℝ
  σs_pos : 0 < σs
  σs_le : σs ≤ 1 / 100
  vs_pos : 0 < vs
  b₀_pos : 0 < b₀

structure LocalChartFamilyBetaParameters extends LocalChartFamilySlimParameters where
  ζ : ℝ
  β : ℕ → ℝ
  ζ_lt : ζ < 1
  β_two : β 2 = β₂
  β₁_pos : 0 < β 1
  β₁_lt_b₀ : β 1 < b₀
  β₁_lt : β 1 < 1
  β_three : β 3 = threeSplittingExclusionThreshold.{0, 0}
  β₁_lt_ζ : β 1 < ζ

structure LocalChartFamilyZeroParameters extends LocalChartFamilyBetaParameters where
  cap : ℝ
  εr : ℝ
  δ' : ℝ
  Λz : ℝ
  cap_pos : 0 < cap
  cap_le : cap ≤ 1 / 100
  εr_pos : 0 < εr
  εr_lt : εr < 1 / 4
  εr_lt_cap : εr < cap
  δ'_pos : 0 < δ'
  Λz_pos : 0 < Λz

structure LocalChartFamilyParameters extends LocalChartFamilyZeroParameters where
  T : ℝ
  e : ℝ
  T_pos : 0 < T
  T_Λz : 20 * Λz ≤ T
  T_Δ : 1600 * (1000000 * Δ) ≤ T
  e_pos : 0 < e
  e_lt : e < 1 / 40
  e_lt3 : e < 1 / 1000

structure LocalChartFamilyToleranceBounds where
  γ : LocalChartFamilyTolerances → ℝ
  γc : LocalChartFamilyCircleParameters → ℝ
  βc : LocalChartFamilyCircleParameters → ℝ
  β₂ : LocalChartFamilyCollarParameters → ℝ
  Δ : LocalChartFamilyExclusionParameters → ℝ
  σc : LocalChartFamilyScaleParameters → ℝ
  ε : LocalChartFamilyScaleParameters → ℝ
  μ : LocalChartFamilyScaleParameters → ℝ
  τ : LocalChartFamilyScaleParameters → ℝ
  s : LocalChartFamilyScaleParameters → ℝ
  b' : LocalChartFamilyScaleParameters → ℝ
  s' : LocalChartFamilyScaleParameters → ℝ
  Λ : LocalChartFamilyEdgeParameters → ℝ
  w : LocalChartFamilyLipschitzParameters → ℝ
  b : LocalChartFamilyVolumeParameters → ℝ
  σs : LocalChartFamilySplitParameters → ℝ
  vs : LocalChartFamilySplitParameters → ℝ
  ζ : LocalChartFamilySlimParameters → ℝ
  β₁ : LocalChartFamilySlimParameters → ℝ
  cap : LocalChartFamilyBetaParameters → ℝ
  T : LocalChartFamilyZeroParameters → ℝ
  e : LocalChartFamilyZeroParameters → ℝ
  Lmax : LocalChartFamilyParameters → ℝ → ℝ
  γ_pos : ∀ p, 0 < γ p
  γc_pos : ∀ p, 0 < γc p
  βc_pos : ∀ p, 0 < βc p
  β₂_pos : ∀ p, 0 < β₂ p
  σc_pos : ∀ p, 0 < σc p
  ε_pos : ∀ p, 0 < ε p
  μ_pos : ∀ p, 0 < μ p
  τ_pos : ∀ p, 0 < τ p
  s_pos : ∀ p, 0 < s p
  b'_pos : ∀ p, 0 < b' p
  s'_pos : ∀ p, 0 < s' p
  Λ_pos : ∀ p, 0 < Λ p
  w_pos : ∀ p, 0 < w p
  b_pos : ∀ p, 0 < b p
  σs_pos : ∀ p, 0 < σs p
  vs_pos : ∀ p, 0 < vs p
  ζ_pos : ∀ p, 0 < ζ p
  β₁_pos : ∀ p, 0 < β₁ p
  cap_pos : ∀ p, 0 < cap p
  e_pos : ∀ p, 0 < e p

structure LocalChartFamilyToleranceBounds.Meets (Rq : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) : Prop where
  γ_le : P.γ ≤ Rq.γ P.toLocalChartFamilyTolerances
  γc_le : P.γc ≤ Rq.γc P.toLocalChartFamilyCircleParameters
  βc_le : P.βc ≤ Rq.βc P.toLocalChartFamilyCircleParameters
  β₂_le : P.β₂ ≤ Rq.β₂ P.toLocalChartFamilyCollarParameters
  Δ_ge : Rq.Δ P.toLocalChartFamilyExclusionParameters ≤ P.Δ
  σc_le : P.σc ≤ Rq.σc P.toLocalChartFamilyScaleParameters
  ε_le : P.ε ≤ Rq.ε P.toLocalChartFamilyScaleParameters
  μ_le : P.μ ≤ Rq.μ P.toLocalChartFamilyScaleParameters
  τ_le : P.τ ≤ Rq.τ P.toLocalChartFamilyScaleParameters
  s_le : P.s ≤ Rq.s P.toLocalChartFamilyScaleParameters
  b'_le : P.b' ≤ Rq.b' P.toLocalChartFamilyScaleParameters
  s'_le : P.s' ≤ Rq.s' P.toLocalChartFamilyScaleParameters
  Λ_le : P.Λ ≤ Rq.Λ P.toLocalChartFamilyEdgeParameters
  w_le : P.w ≤ Rq.w P.toLocalChartFamilyLipschitzParameters
  b_le : P.b ≤ Rq.b P.toLocalChartFamilyVolumeParameters
  σs_le : P.σs ≤ Rq.σs P.toLocalChartFamilySplitParameters
  vs_le : P.vs ≤ Rq.vs P.toLocalChartFamilySplitParameters
  ζ_le : P.ζ ≤ Rq.ζ P.toLocalChartFamilySlimParameters
  β₁_le : P.β 1 ≤ Rq.β₁ P.toLocalChartFamilySlimParameters
  cap_le : P.cap ≤ Rq.cap P.toLocalChartFamilyBetaParameters
  T_ge : Rq.T P.toLocalChartFamilyZeroParameters ≤ P.T
  e_le : P.e ≤ Rq.e P.toLocalChartFamilyZeroParameters

protected def LocalChartFamilyToleranceBounds.trivial : LocalChartFamilyToleranceBounds where
  γ _ := 1
  γc _ := 1
  βc _ := 1
  β₂ _ := 1
  Δ _ := 0
  σc _ := 1
  ε _ := 1
  μ _ := 1
  τ _ := 1
  s _ := 1
  b' _ := 1
  s' _ := 1
  Λ _ := 1
  w _ := 1
  b _ := 1
  σs _ := 1
  vs _ := 1
  ζ _ := 1
  β₁ _ := 1
  cap _ := 1
  T _ := 0
  e _ := 1
  Lmax _ _ := 0
  γ_pos _ := one_pos
  γc_pos _ := one_pos
  βc_pos _ := one_pos
  β₂_pos _ := one_pos
  σc_pos _ := one_pos
  ε_pos _ := one_pos
  μ_pos _ := one_pos
  τ_pos _ := one_pos
  s_pos _ := one_pos
  b'_pos _ := one_pos
  s'_pos _ := one_pos
  Λ_pos _ := one_pos
  w_pos _ := one_pos
  b_pos _ := one_pos
  σs_pos _ := one_pos
  vs_pos _ := one_pos
  ζ_pos _ := one_pos
  β₁_pos _ := one_pos
  cap_pos _ := one_pos
  e_pos _ := one_pos

def LocalChartFamilyToleranceBounds.inf (R₁ R₂ : LocalChartFamilyToleranceBounds) : LocalChartFamilyToleranceBounds where
  γ p := min (R₁.γ p) (R₂.γ p)
  γc p := min (R₁.γc p) (R₂.γc p)
  βc p := min (R₁.βc p) (R₂.βc p)
  β₂ p := min (R₁.β₂ p) (R₂.β₂ p)
  Δ p := max (R₁.Δ p) (R₂.Δ p)
  σc p := min (R₁.σc p) (R₂.σc p)
  ε p := min (R₁.ε p) (R₂.ε p)
  μ p := min (R₁.μ p) (R₂.μ p)
  τ p := min (R₁.τ p) (R₂.τ p)
  s p := min (R₁.s p) (R₂.s p)
  b' p := min (R₁.b' p) (R₂.b' p)
  s' p := min (R₁.s' p) (R₂.s' p)
  Λ p := min (R₁.Λ p) (R₂.Λ p)
  w p := min (R₁.w p) (R₂.w p)
  b p := min (R₁.b p) (R₂.b p)
  σs p := min (R₁.σs p) (R₂.σs p)
  vs p := min (R₁.vs p) (R₂.vs p)
  ζ p := min (R₁.ζ p) (R₂.ζ p)
  β₁ p := min (R₁.β₁ p) (R₂.β₁ p)
  cap p := min (R₁.cap p) (R₂.cap p)
  T p := max (R₁.T p) (R₂.T p)
  e p := min (R₁.e p) (R₂.e p)
  Lmax p V := max (R₁.Lmax p V) (R₂.Lmax p V)
  γ_pos p := lt_min (R₁.γ_pos p) (R₂.γ_pos p)
  γc_pos p := lt_min (R₁.γc_pos p) (R₂.γc_pos p)
  βc_pos p := lt_min (R₁.βc_pos p) (R₂.βc_pos p)
  β₂_pos p := lt_min (R₁.β₂_pos p) (R₂.β₂_pos p)
  σc_pos p := lt_min (R₁.σc_pos p) (R₂.σc_pos p)
  ε_pos p := lt_min (R₁.ε_pos p) (R₂.ε_pos p)
  μ_pos p := lt_min (R₁.μ_pos p) (R₂.μ_pos p)
  τ_pos p := lt_min (R₁.τ_pos p) (R₂.τ_pos p)
  s_pos p := lt_min (R₁.s_pos p) (R₂.s_pos p)
  b'_pos p := lt_min (R₁.b'_pos p) (R₂.b'_pos p)
  s'_pos p := lt_min (R₁.s'_pos p) (R₂.s'_pos p)
  Λ_pos p := lt_min (R₁.Λ_pos p) (R₂.Λ_pos p)
  w_pos p := lt_min (R₁.w_pos p) (R₂.w_pos p)
  b_pos p := lt_min (R₁.b_pos p) (R₂.b_pos p)
  σs_pos p := lt_min (R₁.σs_pos p) (R₂.σs_pos p)
  vs_pos p := lt_min (R₁.vs_pos p) (R₂.vs_pos p)
  ζ_pos p := lt_min (R₁.ζ_pos p) (R₂.ζ_pos p)
  β₁_pos p := lt_min (R₁.β₁_pos p) (R₂.β₁_pos p)
  cap_pos p := lt_min (R₁.cap_pos p) (R₂.cap_pos p)
  e_pos p := lt_min (R₁.e_pos p) (R₂.e_pos p)

theorem LocalChartFamilyToleranceBounds.Meets.inf_left {R₁ R₂ : LocalChartFamilyToleranceBounds} {P : LocalChartFamilyParameters}
    (h : (R₁.inf R₂).Meets P) : R₁.Meets P where
  γ_le := h.γ_le.trans (min_le_left _ _)
  γc_le := h.γc_le.trans (min_le_left _ _)
  βc_le := h.βc_le.trans (min_le_left _ _)
  β₂_le := h.β₂_le.trans (min_le_left _ _)
  Δ_ge := (le_max_left _ _).trans h.Δ_ge
  σc_le := h.σc_le.trans (min_le_left _ _)
  ε_le := h.ε_le.trans (min_le_left _ _)
  μ_le := h.μ_le.trans (min_le_left _ _)
  τ_le := h.τ_le.trans (min_le_left _ _)
  s_le := h.s_le.trans (min_le_left _ _)
  b'_le := h.b'_le.trans (min_le_left _ _)
  s'_le := h.s'_le.trans (min_le_left _ _)
  Λ_le := h.Λ_le.trans (min_le_left _ _)
  w_le := h.w_le.trans (min_le_left _ _)
  b_le := h.b_le.trans (min_le_left _ _)
  σs_le := h.σs_le.trans (min_le_left _ _)
  vs_le := h.vs_le.trans (min_le_left _ _)
  ζ_le := h.ζ_le.trans (min_le_left _ _)
  β₁_le := h.β₁_le.trans (min_le_left _ _)
  cap_le := h.cap_le.trans (min_le_left _ _)
  T_ge := (le_max_left _ _).trans h.T_ge
  e_le := h.e_le.trans (min_le_left _ _)

theorem LocalChartFamilyToleranceBounds.Meets.inf_right {R₁ R₂ : LocalChartFamilyToleranceBounds} {P : LocalChartFamilyParameters}
    (h : (R₁.inf R₂).Meets P) : R₂.Meets P where
  γ_le := h.γ_le.trans (min_le_right _ _)
  γc_le := h.γc_le.trans (min_le_right _ _)
  βc_le := h.βc_le.trans (min_le_right _ _)
  β₂_le := h.β₂_le.trans (min_le_right _ _)
  Δ_ge := (le_max_right _ _).trans h.Δ_ge
  σc_le := h.σc_le.trans (min_le_right _ _)
  ε_le := h.ε_le.trans (min_le_right _ _)
  μ_le := h.μ_le.trans (min_le_right _ _)
  τ_le := h.τ_le.trans (min_le_right _ _)
  s_le := h.s_le.trans (min_le_right _ _)
  b'_le := h.b'_le.trans (min_le_right _ _)
  s'_le := h.s'_le.trans (min_le_right _ _)
  Λ_le := h.Λ_le.trans (min_le_right _ _)
  w_le := h.w_le.trans (min_le_right _ _)
  b_le := h.b_le.trans (min_le_right _ _)
  σs_le := h.σs_le.trans (min_le_right _ _)
  vs_le := h.vs_le.trans (min_le_right _ _)
  ζ_le := h.ζ_le.trans (min_le_right _ _)
  β₁_le := h.β₁_le.trans (min_le_right _ _)
  cap_le := h.cap_le.trans (min_le_right _ _)
  T_ge := (le_max_right _ _).trans h.T_ge
  e_le := h.e_le.trans (min_le_right _ _)

theorem LocalChartFamilyToleranceBounds.inf_Lmax_left (R₁ R₂ : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) :
    R₁.Lmax P V ≤ (R₁.inf R₂).Lmax P V :=
  le_max_left _ _

theorem LocalChartFamilyToleranceBounds.inf_Lmax_right (R₁ R₂ : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) :
    R₂.Lmax P V ≤ (R₁.inf R₂).Lmax P V :=
  le_max_right _ _

def c14Lmax (Rq : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) : ℝ :=
  1 + max 1 (max (400 * V) (Rq.Lmax P V))

theorem c14Lmax_gt (Rq : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) :
    400 * V < c14Lmax Rq P V := by
  unfold c14Lmax
  have := (le_max_left (400 * V) (Rq.Lmax P V)).trans (le_max_right 1 _)
  linarith

theorem c14Lmax_ge (Rq : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) :
    Rq.Lmax P V ≤ c14Lmax Rq P V := by
  unfold c14Lmax
  have := (le_max_right (400 * V) (Rq.Lmax P V)).trans (le_max_right 1 _)
  linarith

theorem c14Lmax_gt_one (Rq : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) :
    1 < c14Lmax Rq P V := by
  unfold c14Lmax
  have := le_max_left 1 (max (400 * V) (Rq.Lmax P V))
  linarith

theorem c14Lmax_pos (Rq : LocalChartFamilyToleranceBounds) (P : LocalChartFamilyParameters) (V : ℝ) :
    0 < c14Lmax Rq P V :=
  one_pos.trans (c14Lmax_gt_one Rq P V)

theorem c14_stage_circ (t : LocalChartFamilyTolerances) {a₂ r : ℝ} (ha₂ : 0 < a₂) (hr : 0 < r)
    {Q : ℝ → ℝ → Prop}
    (h : ∀ γ : ℝ, 0 < γ → γ < 1 / 10 → ∃ β₀ : ℝ, 0 < β₀ ∧ β₀ ≤ a₂ ∧ Q γ β₀) :
    ∃ p : LocalChartFamilyCircleParameters, p.toLocalChartFamilyTolerances = t ∧ p.a₂ = a₂ ∧ p.γ ≤ r ∧ Q p.γ p.β₀ := by
  have hT := t.γT_pos
  have hγ : 0 < min r (min (t.γT / 20) (1 / 20)) := by positivity
  have hγ1 : min r (min (t.γT / 20) (1 / 20)) < 1 / 10 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  obtain ⟨β₀, hβ₀, hβ₀a, hQ⟩ := h _ hγ hγ1
  exact ⟨{
    toLocalChartFamilyTolerances := t
    a₂ := a₂
    γ := min r (min (t.γT / 20) (1 / 20))
    β₀ := β₀
    a₂_pos := ha₂
    γ_pos := hγ
    γ_lt := hγ1
    γ_le_γT := (min_le_right _ _).trans (min_le_left _ _)
    β₀_pos := hβ₀
    β₀_le := hβ₀a }, rfl, rfl, min_le_left _ _, hQ⟩

theorem c14_stage_collar (p : LocalChartFamilyCircleParameters) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ Q βc γc σ₀ Δ₀) :
    ∃ q : LocalChartFamilyCollarParameters, q.toLocalChartFamilyCircleParameters = p ∧ q.βc ≤ r₁ ∧ q.γc ≤ r₂ ∧
      Q q.βc q.γc q.σ₀ q.Δ₀ := by
  have hγc : 0 < min r₂ (1 / 200) := by positivity
  have hγc1 : min r₂ (1 / 200) < 1 / 100 := (min_le_right _ _).trans_lt (by norm_num)
  have hβc : 0 < min r₁ (min r₂ (1 / 200) / 2000) := by positivity
  have hβcγ : min r₁ (min r₂ (1 / 200) / 2000) < min r₂ (1 / 200) / 1000 :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hQ⟩ := h _ _ hβc hβcγ hγc hγc1
  exact ⟨{
    toLocalChartFamilyCircleParameters := p
    βc := min r₁ (min r₂ (1 / 200) / 2000)
    γc := min r₂ (1 / 200)
    σ₀ := σ₀
    Δ₀ := Δ₀
    βc_pos := hβc
    βc_lt := hβcγ
    γc_pos := hγc
    γc_lt := hγc1
    σ₀_pos := hσ₀
    Δ₀_pos := hΔ₀ }, rfl, min_le_left _ _, min_le_left _ _, hQ⟩

theorem c14_stage_excl (p : LocalChartFamilyCollarParameters) {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ → Prop}
    (h : ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ p.β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → p.Δ₀ ≤ Δ → Q β₂ Δ) :
    ∃ q : LocalChartFamilyExclusionParameters, q.toLocalChartFamilyCollarParameters = p ∧ q.β₂ ≤ r ∧
      ∀ Δ : ℝ, 100 / q.β₂ < Δ → q.Δ₀ ≤ Δ → Q q.β₂ Δ := by
  have hβ₀ := p.β₀_pos
  have hT := p.γT_pos
  have hβ : 0 < min p.β₀ (min r (min (1 / 10000000) (p.γT / 20))) := by positivity
  have h7 : min p.β₀ (min r (min (1 / 10000000) (p.γT / 20))) ≤ 1 / 10000000 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hβ1 : min p.β₀ (min r (min (1 / 10000000) (p.γT / 20))) < 1 / 100 :=
    h7.trans_lt (by norm_num)
  refine ⟨{
    toLocalChartFamilyCollarParameters := p
    β₂ := min p.β₀ (min r (min (1 / 10000000) (p.γT / 20)))
    β₂_pos := hβ
    β₂_le := min_le_left _ _
    β₂_lt := hβ1
    β₂_le7 := h7
    β₂_le_γT := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) },
    rfl, (min_le_right _ _).trans (min_le_left _ _), fun Δ hΔ hΔ₀ => ?_⟩
  exact h _ Δ hβ (min_le_left _ _) hβ1 hΔ hΔ₀

theorem c14_stage_scale (p : LocalChartFamilyExclusionParameters) (r : ℝ) {Q : ℝ → ℝ → ℝ → Prop}
    (h : ∀ Δ : ℝ, 100 / p.β₂ < Δ → p.Δ₀ ≤ Δ →
      ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∃ bc₀ : ℝ, 0 < bc₀ ∧ Q Δ τ₀ bc₀) :
    ∃ q : LocalChartFamilyScaleParameters, q.toLocalChartFamilyExclusionParameters = p ∧ r ≤ q.Δ ∧ Q q.Δ q.τ₀ q.bc₀ := by
  set Δ := max (max p.Δ₀ r) (max (100 / p.β₂ + 1)
    (max (504000 * (4000 / p.γc) ^ 2 + 1) (1000000 + 1))) with hΔd
  have h1 : 100 / p.β₂ < Δ :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have h2 : p.Δ₀ ≤ Δ := (le_max_left _ _).trans (le_max_left _ _)
  have h3 : r ≤ Δ := (le_max_right _ _).trans (le_max_left _ _)
  have h4 : 504000 * (4000 / p.γc) ^ 2 < Δ :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  have h5 : (1000000 : ℝ) < Δ :=
    (lt_add_one _).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))
  obtain ⟨τ₀, hτ₀, bc₀, hbc₀, hQ⟩ := h Δ h1 h2
  exact ⟨{
    toLocalChartFamilyExclusionParameters := p
    Δ := Δ
    τ₀ := τ₀
    bc₀ := bc₀
    Δ_gt := h1
    Δ₀_le := h2
    Δ_gt6 := h5
    Δ_root := h4
    τ₀_pos := hτ₀
    bc₀_pos := hbc₀ }, rfl, h3, hQ⟩

theorem sqrt_lt_of_lt_sq_div {ε τ : ℝ} (hε : 0 < ε) (hτ0 : 0 ≤ τ) (hτ : τ < (ε ^ 2 / 2800) ^ 2) :
    140 * Real.sqrt τ < ε ^ 2 / 20 := by
  have h : Real.sqrt τ < ε ^ 2 / 2800 := by
    rw [show ε ^ 2 / 2800 = Real.sqrt ((ε ^ 2 / 2800) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt hτ0 hτ
  linarith

theorem four_mul_mul_lt_of_le_div {τ Δ β₂ : ℝ} (hΔ : 0 < Δ) (hβ₂ : 0 < β₂)
    (hτ : τ ≤ β₂ / (8 * Δ)) : 4 * τ * Δ < β₂ := by
  have h := (le_div_iff₀ (by positivity)).mp hτ
  nlinarith only [h, hβ₂]

theorem lt_of_le_half {x c : ℝ} (hc : 0 < c) (h : x ≤ c / 2) : x < c := by linarith

theorem c14_stage_edge (p : LocalChartFamilyScaleParameters) {rσc rε rμ rτ rs rb' rs' : ℝ} (hrσc : 0 < rσc)
    (hrε : 0 < rε) (hrμ : 0 < rμ) (hrτ : 0 < rτ) (hrs : 0 < rs) (hrb' : 0 < rb') (hrs' : 0 < rs')
    {Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ σc ε μ τ : ℝ, 0 < σc → σc ≤ p.σ₀ → σc < 1 → 0 < ε → ε < 1 / 100 → 0 < μ →
        μ ≤ 1 / 1000000 → 0 < τ → τ ≤ p.τ₀ → 140 * Real.sqrt τ < ε ^ 2 / 20 → ε ≤ 1 / 10 ^ 8 →
        μ ≤ 1 / 10 ^ 8 →
      ∀ s b' s' : ℝ, 0 < s → s < 1 / 100 → s < b' / 100000 → s < s' / 100000 →
        b' < 1 / (1000000 * p.Δ) → s' < 1 / (1000000 * p.Δ) →
        b' < τ * p.Δ / 1000000000 → s' < τ * p.Δ / 1000000000 → ∃ a₀ b₁ : ℝ, 0 < a₀ ∧ 0 < b₁ ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ p.a₂ → σ ≤ threeSplittingExclusionThreshold.{0, 0} → σ ≤ a₀ →
        Q σc ε μ τ s b' s' a₀ b₁ σ) :
    ∃ q : LocalChartFamilyEdgeParameters, q.toLocalChartFamilyScaleParameters = p ∧ q.σc ≤ rσc ∧ q.ε ≤ rε ∧ q.μ ≤ rμ ∧ q.τ ≤ rτ ∧
      q.s ≤ rs ∧ q.b' ≤ rb' ∧ q.s' ≤ rs' ∧ Q q.σc q.ε q.μ q.τ q.s q.b' q.s' q.a₀ q.b₁ q.σ := by
  have hσ₀ := p.σ₀_pos
  have hτ₀ := p.τ₀_pos
  have hγc := p.γc_pos
  have hβ₂ := p.β₂_pos
  have hΔ : 0 < p.Δ := (by norm_num : (0 : ℝ) < 1000000).trans p.Δ_gt6
  have hthr := threeSplittingExclusionThreshold_pos.{0, 0}
  let σc : ℝ := min (min p.σ₀ rσc) (1 / 10 ^ 10)
  have hσc : 0 < σc := lt_min (lt_min hσ₀ hrσc) (by norm_num)
  have hσcσ₀ : σc ≤ p.σ₀ := by exact (min_le_left _ _).trans (min_le_left _ _)
  have hσcR : σc ≤ rσc := by exact (min_le_left _ _).trans (min_le_right _ _)
  have hσc10 : σc ≤ 1 / 10 ^ 10 := by exact min_le_right _ _
  have hσc1 : σc < 1 := hσc10.trans_lt (by norm_num)
  let ε : ℝ := min rε (min (1 / 10 ^ 8) (p.γc / 16000))
  have hε : 0 < ε := lt_min hrε (lt_min (by norm_num) (div_pos hγc (by norm_num)))
  have hεR : ε ≤ rε := by exact min_le_left _ _
  have hε8 : ε ≤ 1 / 10 ^ 8 := by exact (min_le_right _ _).trans (min_le_left _ _)
  have hεγ : ε < p.γc / 8000 := by
    have : ε ≤ p.γc / 16000 := by exact (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this, hγc]
  have hε1 : ε < 1 / 100 := hε8.trans_lt (by norm_num)
  let μ : ℝ := min rμ (1 / (2 * 10 ^ 8))
  have hμ : 0 < μ := lt_min hrμ (by norm_num)
  have hμR : μ ≤ rμ := by exact min_le_left _ _
  have hμh : μ ≤ 1 / (2 * 10 ^ 8) := by exact min_le_right _ _
  have hμ8 : μ ≤ 1 / 10 ^ 8 := hμh.trans (by norm_num)
  have hμ8' : μ < 1 / 10 ^ 8 := hμh.trans_lt (by norm_num)
  have hμ6 : μ ≤ 1 / 1000000 := hμh.trans (by norm_num)
  let τ : ℝ := min p.τ₀ (min rτ (min (1 / 10 ^ 30)
    (min ((p.γc / 4000) ^ 2 / 7560) (min ((ε ^ 2 / 2800) ^ 2 / 2) (p.β₂ / (8 * p.Δ))))))
  have hτ : 0 < τ :=
    lt_min hτ₀ (lt_min hrτ (lt_min (by norm_num)
      (lt_min (div_pos (pow_pos (div_pos hγc (by norm_num)) _) (by norm_num))
        (lt_min (div_pos (pow_pos (div_pos (pow_pos hε _) (by norm_num)) _) (by norm_num))
          (div_pos hβ₂ (mul_pos (by norm_num) hΔ))))))
  have hττ₀ : τ ≤ p.τ₀ := by exact min_le_left _ _
  have hτR : τ ≤ rτ := by exact (min_le_right _ _).trans (min_le_left _ _)
  have hτ30 : τ ≤ 1 / 10 ^ 30 := by
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ8 : τ < 1 / 10 ^ 8 := hτ30.trans_lt (by norm_num)
  have hτroot : τ < (p.γc / 4000) ^ 2 / 3780 := by
    have : τ ≤ (p.γc / 4000) ^ 2 / 7560 := by
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))
    have hK : 0 < (p.γc / 4000) ^ 2 := pow_pos (div_pos hγc (by norm_num)) _
    linarith only [this, hK]
  have hτε : τ < (ε ^ 2 / 2800) ^ 2 := by
    have : τ ≤ (ε ^ 2 / 2800) ^ 2 / 2 := by
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hK : 0 < (ε ^ 2 / 2800) ^ 2 := pow_pos (div_pos (pow_pos hε _) (by norm_num)) _
    exact lt_of_le_half hK this
  have hτΔ : 4 * τ * p.Δ < p.β₂ := by
    refine four_mul_mul_lt_of_le_div hΔ hβ₂ ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hθ := sqrt_lt_of_lt_sq_div hε hτ.le hτε
  let b' : ℝ := min rb' (min (1 / (2 * (1000000 * p.Δ)))
    (min (τ * p.Δ / (2 * 1000000000)) (1 / (2 * 10 ^ 8))))
  have hb' : 0 < b' :=
    lt_min hrb' (lt_min (one_div_pos.mpr (mul_pos (by norm_num) (mul_pos (by norm_num) hΔ)))
      (lt_min (div_pos (mul_pos hτ hΔ) (by norm_num)) (by norm_num)))
  have hb'R : b' ≤ rb' := by exact min_le_left _ _
  have hb'D : b' < 1 / (1000000 * p.Δ) := by
    refine lt_div_of_le_div_two_mul one_pos (by positivity) ?_
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hb'E : b' < τ * p.Δ / 1000000000 := by
    refine lt_div_of_le_div_two_mul (by positivity) (by norm_num) ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb'8 : b' < 1 / 10 ^ 8 := by
    refine lt_div_of_le_div_two_mul one_pos (by norm_num) ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let s' : ℝ := min rs' (min (1 / (2 * (1000000 * p.Δ)))
    (min (τ * p.Δ / (2 * 1000000000)) (1 / (2 * 10 ^ 8))))
  have hs' : 0 < s' :=
    lt_min hrs' (lt_min (one_div_pos.mpr (mul_pos (by norm_num) (mul_pos (by norm_num) hΔ)))
      (lt_min (div_pos (mul_pos hτ hΔ) (by norm_num)) (by norm_num)))
  have hs'R : s' ≤ rs' := by exact min_le_left _ _
  have hs'D : s' < 1 / (1000000 * p.Δ) := by
    refine lt_div_of_le_div_two_mul one_pos (by positivity) ?_
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hs'E : s' < τ * p.Δ / 1000000000 := by
    refine lt_div_of_le_div_two_mul (by positivity) (by norm_num) ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs'8 : s' < 1 / 10 ^ 8 := by
    refine lt_div_of_le_div_two_mul one_pos (by norm_num) ?_
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let s : ℝ := min rs (min (min b' s' / (2 * 100000)) (1 / (2 * 10 ^ 6)))
  have hs : 0 < s :=
    lt_min hrs (lt_min (div_pos (lt_min hb' hs') (by norm_num)) (by norm_num))
  have hsR : s ≤ rs := by exact min_le_left _ _
  have hs6 : s < 1 / 10 ^ 6 := by
    refine lt_div_of_le_div_two_mul one_pos (by norm_num) ?_
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hs1 : s < 1 / 100 := hs6.trans (by norm_num)
  have hsm : s ≤ min b' s' / (2 * 100000) := by
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hsb' : s < b' / 100000 :=
    lt_div_of_le_div_two_mul hb' (by norm_num) (hsm.trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (by norm_num)))
  have hss' : s < s' / 100000 :=
    lt_div_of_le_div_two_mul hs' (by norm_num) (hsm.trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (by norm_num)))
  obtain ⟨a₀, b₁, ha₀, hb₁, hQ⟩ := h σc ε μ τ hσc hσcσ₀ hσc1 hε hε1 hμ hμ6 hτ hττ₀ hθ hε8 hμ8 s b'
    s' hs hs1 hsb' hss' hb'D hs'D hb'E hs'E
  have ha₂ := p.a₂_pos
  have hσ : 0 < min (min p.a₂ threeSplittingExclusionThreshold.{0, 0}) a₀ :=
    lt_min (lt_min ha₂ hthr) ha₀
  exact ⟨{
    toLocalChartFamilyScaleParameters := p
    σc := σc
    ε := ε
    μ := μ
    τ := τ
    s := s
    b' := b'
    s' := s'
    a₀ := a₀
    b₁ := b₁
    σ := min (min p.a₂ threeSplittingExclusionThreshold.{0, 0}) a₀
    σc_pos := hσc
    σc_le := hσcσ₀
    σc_lt := hσc1
    ε_pos := hε
    ε_lt := hε1
    μ_pos := hμ
    μ_le := hμ6
    τ_pos := hτ
    τ_le := hττ₀
    τ_sqrt := hθ
    ε_le8 := hε8
    μ_le8 := hμ8
    s_pos := hs
    s_lt := hs1
    s_lt_b' := hsb'
    s_lt_s' := hss'
    b'_lt := hb'D
    s'_lt := hs'D
    b'_lt_τ := hb'E
    s'_lt_τ := hs'E
    a₀_pos := ha₀
    b₁_pos := hb₁
    σ_pos := hσ
    σ_le_a₂ := (min_le_left _ _).trans (min_le_left _ _)
    σ_le_thr := (min_le_left _ _).trans (min_le_right _ _)
    σ_le_a₀ := min_le_right _ _
    sigma_c_le_one_over_ten_pow_ten := hσc10
    tau_le_one_over_ten_pow_thirty := hτ30
    ε_root := hεγ
    τ_root := hτroot
    τ_ε := hτε
    μ_lt8 := hμ8'
    τ_lt8 := hτ8
    τΔ_lt := hτΔ
    b'_lt8 := hb'8
    s'_lt8 := hs'8
    s_lt6 := hs6 }, rfl, hσcR, hεR, hμR, hτR, hsR, hb'R, hs'R,
    hQ _ hσ ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)⟩

theorem c14_staged_budget {γc ε Δ Λ τ : ℝ} (hγc : 0 < γc) (hε : ε < γc / 8000)
    (hΔ : 504000 * (4000 / γc) ^ 2 < Δ) (hΛ : Λ < γc / (1200000 * Δ)) (hτ0 : 0 ≤ τ)
    (hτ : τ < (γc / 4000) ^ 2 / 3780) :
    2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 := by
  have hK : 0 < γc / 4000 := by positivity
  have hK2 : 0 < (γc / 4000) ^ 2 := by positivity
  have he : (4000 / γc) ^ 2 = 1 / (γc / 4000) ^ 2 := by rw [div_pow, div_pow, one_div_div]
  rw [he, mul_one_div, div_lt_iff₀ hK2] at hΔ
  have hΔpos : 0 < Δ := by nlinarith only [hΔ, hK2, hK]
  have h1 : 504000 / Δ < (γc / 4000) ^ 2 := by
    rw [div_lt_iff₀ hΔpos]; nlinarith only [hΔ]
  have h2 : 0 ≤ 504000 / Δ + 3780 * τ := by positivity
  have h3 : Real.sqrt (504000 / Δ + 3780 * τ) < 3 / 2 * (γc / 4000) := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith only [h1, hτ, hK, hK2]
  have h4 : 300 * Δ * Λ < γc / 4000 := by
    have hdiv := (lt_div_iff₀ (by positivity)).mp hΛ
    nlinarith only [hdiv]
  nlinarith only [hε, h4, h3, hγc]

theorem c14_stage_lip (p : LocalChartFamilyEdgeParameters) {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ → Prop}
    (h : ∀ Λ : ℝ, 0 < Λ → p.Δ * Λ * 2000000 ≤ 1 / 100 → Λ < 1 / (1000000 * p.Δ) →
        100 * p.Δ * Λ ≤ 1 / 1000000 →
        2 * p.ε + 300 * p.Δ * Λ + Real.sqrt (504000 / p.Δ + 3780 * p.τ) < p.γc / 1000 →
        Λ < p.s' / (100000000 * p.Δ ^ 2) → 100 * p.Δ * Λ ≤ 1 / 10 ^ 8 →
      ∃ w₀ : ℝ, 0 < w₀ ∧ Q Λ w₀) :
    ∃ q : LocalChartFamilyLipschitzParameters, q.toLocalChartFamilyEdgeParameters = p ∧ q.Λ ≤ r ∧ Q q.Λ q.w₀ := by
  have hΔ : 0 < p.Δ := by nlinarith only [p.Δ_gt6]
  have hγc := p.γc_pos
  have hs'p : 0 < p.s' := by nlinarith only [p.s_pos, p.s_lt_s']
  have hCρ := p.Cρ_pos
  have he₁ := p.e₁_pos
  have hC₁ := p.C₁_pos
  obtain ⟨Λ, hΛd⟩ : ∃ Λ : ℝ, Λ = min r (min (1 / (10 ^ 12 * p.Δ))
      (min (p.γc / (2 * (1200000 * p.Δ))) (min (p.s' / (2 * (100000000 * p.Δ ^ 2)))
      (min (1 / (2000000 * p.Cρ * p.Δ)) (p.e₁ / (2000 * p.C₁ * p.Δ)))))) := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by rw [hΛd]; positivity
  have hΛR : Λ ≤ r := by rw [hΛd]; exact min_le_left _ _
  have hΛ12 : Λ ≤ 1 / (10 ^ 12 * p.Δ) := by
    rw [hΛd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hΛγ : Λ ≤ p.γc / (2 * (1200000 * p.Δ)) := by
    rw [hΛd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΛs : Λ ≤ p.s' / (2 * (100000000 * p.Δ ^ 2)) := by
    rw [hΛd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hΛC : Λ ≤ 1 / (2000000 * p.Cρ * p.Δ) := by
    rw [hΛd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hΛe : Λ ≤ p.e₁ / (2000 * p.C₁ * p.Δ) := by
    rw [hΛd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hΔΛ : Λ * (10 ^ 12 * p.Δ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hΛ12
  have hc1 : p.Δ * Λ * 2000000 ≤ 1 / 100 := by nlinarith only [hΔΛ]
  have hc2 : Λ < 1 / (1000000 * p.Δ) :=
    hΛ12.trans_lt (div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith only [hΔ]))
  have hc3 : 100 * p.Δ * Λ ≤ 1 / 1000000 := by nlinarith only [hΔΛ]
  have hroot : Λ < p.γc / (1200000 * p.Δ) := lt_div_of_le_div_two_mul hγc (by positivity) hΛγ
  have hbudget := c14_staged_budget hγc p.ε_root p.Δ_root hroot p.τ_pos.le p.τ_root
  have hc5 : Λ < p.s' / (100000000 * p.Δ ^ 2) := lt_div_of_le_div_two_mul hs'p (by positivity) hΛs
  have hc6 : 100 * p.Δ * Λ ≤ 1 / 10 ^ 8 := by nlinarith only [hΔΛ]
  have hL : 1000000 * p.Δ * Λ < 1 / 100000 := by nlinarith only [hΔΛ]
  have h8 : 100 * p.Δ * Λ < 1 / 10 ^ 8 := by nlinarith only [hΔΛ]
  have hCρΔΛ : p.Cρ * p.Δ * Λ < 1 / 1000000 := by
    have hdiv := (le_div_iff₀ (by positivity)).mp hΛC
    nlinarith only [hdiv]
  have he₁ΔΛ : p.Δ * Λ < p.e₁ / (1000 * p.C₁) := by
    have hdiv := (le_div_iff₀ (by positivity)).mp hΛe
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hdiv, he₁]
  have hone : 200000000 * p.Δ * Λ < 1 := by nlinarith only [hΔΛ]
  obtain ⟨w₀, hw₀, hQ⟩ := h Λ hΛ hc1 hc2 hc3 hbudget hc5 hc6
  exact ⟨{
    toLocalChartFamilyEdgeParameters := p
    Λ := Λ
    w₀ := w₀
    Λ_pos := hΛ
    Λ_c1 := hc1
    Λ_c2 := hc2
    Λ_c3 := hc3
    budget := hbudget
    Λ_c5 := hc5
    Λ_c6 := hc6
    Λ_root := hroot
    LΛ_lt := hL
    ΔΛ_lt8 := h8
    CρΔΛ_lt := hCρΔΛ
    ΔΛ_lt_e₁ := he₁ΔΛ
    ΔΛ_lt_one := hone
    w₀_pos := hw₀ }, rfl, hΛR, hQ⟩

theorem c14_stage_vol (p : LocalChartFamilyLipschitzParameters) {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ → Prop}
    (h : ∀ w : ℝ, 0 < w → w < p.w₀ → w < 4 * Real.pi / 3 → ∃ bd₀ : ℝ, 0 < bd₀ ∧ Q w bd₀) :
    ∃ q : LocalChartFamilyVolumeParameters, q.toLocalChartFamilyLipschitzParameters = p ∧ q.w ≤ r ∧ Q q.w q.bd₀ := by
  have hw₀ := p.w₀_pos
  have hw : 0 < min r (min (p.w₀ / 2) 1) := by positivity
  have hww : min r (min (p.w₀ / 2) 1) < p.w₀ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hwπ : min r (min (p.w₀ / 2) 1) < 4 * Real.pi / 3 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_gt_three])
  obtain ⟨bd₀, hbd₀, hQ⟩ := h _ hw hww hwπ
  exact ⟨{
    toLocalChartFamilyLipschitzParameters := p
    w := min r (min (p.w₀ / 2) 1)
    bd₀ := bd₀
    w_pos := hw
    w_lt := hww
    w_lt_pi := hwπ
    bd₀_pos := hbd₀ }, rfl, min_le_left _ _, hQ⟩

theorem c14_stage_split (p : LocalChartFamilyVolumeParameters) {r : ℝ} (hr : 0 < r) {Q : ℝ → Prop}
    (h : ∀ b : ℝ, 0 < b → b < p.s / 100000 → b < p.bc₀ → b < p.b₁ → 100 * p.Δ < b⁻¹ →
      b < p.bd₀ → Q b) :
    ∃ q : LocalChartFamilySplitParameters, q.toLocalChartFamilyVolumeParameters = p ∧ q.b ≤ r ∧ Q q.b := by
  have hΔ : 0 < p.Δ := by linarith [p.Δ_gt6]
  have hs := p.s_pos
  have hbc₀ := p.bc₀_pos
  have hb₁ := p.b₁_pos
  have hbd₀ := p.bd₀_pos
  obtain ⟨b, hbd⟩ : ∃ b : ℝ, b = min r (min (p.s / (2 * 100000)) (min (p.bc₀ / 2)
      (min (p.b₁ / 2) (min (p.bd₀ / 2) (min (1 / (200 * p.Δ)) (1 / (2 * 10 ^ 6))))))) :=
    ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbd]; positivity
  have hbR : b ≤ r := by rw [hbd]; exact min_le_left _ _
  have hbs : b < p.s / 100000 := by
    refine lt_div_of_le_div_two_mul hs (by norm_num) ?_
    rw [hbd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hbc : b < p.bc₀ := by
    refine lt_of_le_half hbc₀ ?_
    rw [hbd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbb₁ : b < p.b₁ := by
    refine lt_of_le_half hb₁ ?_
    rw [hbd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hbbd : b < p.bd₀ := by
    refine lt_of_le_half hbd₀ ?_
    rw [hbd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hinv : 100 * p.Δ < b⁻¹ := by
    refine lt_inv_of_le_one_div hb hΔ ?_
    rw [hbd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hb6 : b < 1 / 10 ^ 6 := by
    refine lt_div_of_le_div_two_mul one_pos (by norm_num) ?_
    rw [hbd]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  exact ⟨{
    toLocalChartFamilyVolumeParameters := p
    b := b
    b_pos := hb
    b_lt_s := hbs
    b_lt_bc₀ := hbc
    b_lt_b₁ := hbb₁
    b_inv := hinv
    b_lt_bd₀ := hbbd
    b_lt6 := hb6 }, rfl, hbR, h b hb hbs hbc hbb₁ hinv hbbd⟩

theorem c14_stage_slim (p : LocalChartFamilySplitParameters) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {Q : ℝ → ℝ → ℝ → Prop}
    (h : ∀ σs vs : ℝ, 0 < σs → σs ≤ 1 / 100 → 0 < vs → ∃ b₀ : ℝ, 0 < b₀ ∧ Q σs vs b₀) :
    ∃ q : LocalChartFamilySlimParameters, q.toLocalChartFamilySplitParameters = p ∧ q.σs ≤ r₁ ∧ q.vs ≤ r₂ ∧ Q q.σs q.vs q.b₀ := by
  have hσs : 0 < min r₁ (1 / 100) := by positivity
  obtain ⟨b₀, hb₀, hQ⟩ := h _ r₂ hσs (min_le_right _ _) hr₂
  exact ⟨{
    toLocalChartFamilySplitParameters := p
    σs := min r₁ (1 / 100)
    vs := r₂
    b₀ := b₀
    σs_pos := hσs
    σs_le := min_le_right _ _
    vs_pos := hr₂
    b₀_pos := hb₀ }, rfl, min_le_left _ _, le_rfl, hQ⟩

theorem c14_stage_beta (p : LocalChartFamilySlimParameters) {rζ rβ : ℝ} (hrζ : 0 < rζ) (hrβ : 0 < rβ)
    {Q : (ℕ → ℝ) → ℝ → ℝ → Prop}
    (h : ∀ β : ℕ → ℝ, β 2 = p.β₂ → 0 < β 1 → β 1 < p.b₀ → β 1 < 1 →
        β 3 ≤ threeSplittingExclusionThreshold.{0, 0} →
      ∀ ζ cap : ℝ, β 1 < ζ → ζ < 1 → 0 < cap → Q β ζ cap) :
    ∃ q : LocalChartFamilyBetaParameters, q.toLocalChartFamilySlimParameters = p ∧ q.ζ ≤ rζ ∧ q.β 1 ≤ rβ ∧
      ∀ cap : ℝ, 0 < cap → Q q.β q.ζ cap := by
  have hb₀ := p.b₀_pos
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℝ, ζ = min rζ (1 / 2) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζd]; positivity
  have hζR : ζ ≤ rζ := by rw [hζd]; exact min_le_left _ _
  have hζ1 : ζ < 1 := by rw [hζd]; exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨β₁, hβ₁d⟩ : ∃ β₁ : ℝ, β₁ = min (p.b₀ / 2) (min (ζ / 2) rβ) := ⟨_, rfl⟩
  have hβ₁ : 0 < β₁ := by rw [hβ₁d]; positivity
  have hβ₁b₀ : β₁ < p.b₀ := by rw [hβ₁d]; exact (min_le_left _ _).trans_lt (by linarith)
  have hβ₁ζ : β₁ < ζ := by
    rw [hβ₁d]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hβ₁R : β₁ ≤ rβ := by rw [hβ₁d]; exact (min_le_right _ _).trans (min_le_right _ _)
  let β : ℕ → ℝ := fun n =>
    if n = 2 then p.β₂ else if n = 3 then threeSplittingExclusionThreshold.{0, 0} else β₁
  have hβ2 : β 2 = p.β₂ := by simp [β]
  have hβ1 : β 1 = β₁ := by simp [β]
  have hβ3 : β 3 = threeSplittingExclusionThreshold.{0, 0} := by simp [β]
  have h1 : 0 < β 1 := by rw [hβ1]; exact hβ₁
  have h2 : β 1 < p.b₀ := by rw [hβ1]; exact hβ₁b₀
  have h3 : β 1 < ζ := by rw [hβ1]; exact hβ₁ζ
  have h4 : β 1 < 1 := h3.trans hζ1
  have h5 : β 1 ≤ rβ := by rw [hβ1]; exact hβ₁R
  have hQ := h β hβ2 h1 h2 h4 hβ3.le
  exact ⟨{
    toLocalChartFamilySlimParameters := p
    ζ := ζ
    β := β
    ζ_lt := hζ1
    β_two := hβ2
    β₁_pos := h1
    β₁_lt_b₀ := h2
    β₁_lt := h4
    β_three := hβ3
    β₁_lt_ζ := h3 }, rfl, hζR, h5, fun cap hcap => hQ ζ cap h3 hζ1 hcap⟩

theorem c14_stage_zero (p : LocalChartFamilyBetaParameters) {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ → ℝ → Prop}
    (h : ∀ cap : ℝ, 0 < cap → ∃ εr δ' Λ' : ℝ, 0 < εr ∧ εr < 1 / 4 ∧ εr < cap ∧ 0 < δ' ∧
      0 < Λ' ∧ Q εr δ' Λ') :
    ∃ q : LocalChartFamilyZeroParameters, q.toLocalChartFamilyBetaParameters = p ∧ q.cap ≤ r ∧ Q q.εr q.δ' q.Λz := by
  have hcap : 0 < min r (1 / 100) := by positivity
  obtain ⟨εr, δ', Λz, hεr, hεr4, hεrcap, hδ', hΛz, hQ⟩ := h _ hcap
  exact ⟨{
    toLocalChartFamilyBetaParameters := p
    cap := min r (1 / 100)
    εr := εr
    δ' := δ'
    Λz := Λz
    cap_pos := hcap
    cap_le := min_le_right _ _
    εr_pos := hεr
    εr_lt := hεr4
    εr_lt_cap := hεrcap
    δ'_pos := hδ'
    Λz_pos := hΛz }, rfl, min_le_left _ _, hQ⟩

theorem c14_stage (p : LocalChartFamilyZeroParameters) (rT : ℝ) {re : ℝ} (hre : 0 < re)
    {Q : ℝ → ℝ → Prop}
    (h : ∀ T : ℝ, 0 < T → 20 * p.Λz ≤ T → ∀ e : ℝ, 0 < e → e < 1 / 40 → Q T e) :
    ∃ q : LocalChartFamilyParameters, q.toLocalChartFamilyZeroParameters = p ∧ rT ≤ q.T ∧ q.e ≤ re ∧ Q q.T q.e := by
  have hΛz := p.Λz_pos
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = max (max (20 * p.Λz) rT) (1600 * (1000000 * p.Δ)) := ⟨_, rfl⟩
  have hTΛ : 20 * p.Λz ≤ T := by rw [hTd]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hTR : rT ≤ T := by rw [hTd]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hTΔ : 1600 * (1000000 * p.Δ) ≤ T := by rw [hTd]; exact le_max_right _ _
  have hT : 0 < T := (by positivity : (0 : ℝ) < 20 * p.Λz).trans_le hTΛ
  have he : 0 < min re (1 / 2000) := by positivity
  have he3 : min re (1 / 2000) < 1 / 1000 := (min_le_right _ _).trans_lt (by norm_num)
  have he1 : min re (1 / 2000) < 1 / 40 := he3.trans (by norm_num)
  exact ⟨{
    toLocalChartFamilyZeroParameters := p
    T := T
    e := min re (1 / 2000)
    T_pos := hT
    T_Λz := hTΛ
    T_Δ := hTΔ
    e_pos := he
    e_lt := he1
    e_lt3 := he3 }, rfl, hTR, min_le_left _ _, h T hT hTΛ _ he he1⟩

theorem LocalChartFamilyParameters.numerics (P : LocalChartFamilyParameters) :
    0 ≤ P.Λ ∧ 0 < P.Δ ∧ P.μ ≤ 1 / 100 ∧ P.τ ≤ 1 / 100 ∧ 100 * P.Δ * P.Λ ≤ 1 / 100 ∧
      P.e ≤ 1 / 8 := by
  refine ⟨P.Λ_pos.le, by linarith [P.Δ_gt6], P.μ_le.trans (by norm_num),
    P.tau_le_one_over_ten_pow_thirty.trans (by norm_num), P.Λ_c3.trans (by norm_num), ?_⟩
  linarith [P.e_lt]

theorem LocalChartFamilyParameters.gram_numerics (P : LocalChartFamilyParameters) :
    0 < P.γT ∧ P.γT ≤ 1 ∧ P.γ ≤ P.γT / 20 ∧ P.β 2 ≤ 1 / 10000000 ∧ P.β 2 ≤ P.γT / 20 := by
  rw [P.β_two]
  exact ⟨P.γT_pos, P.γT_le, P.γ_le_γT, P.β₂_le7, P.β₂_le_γT⟩

end DifferentialGeometry.Geometry.Collapse
