module

public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
public import DifferentialGeometry.Geometry.Collapse.RescaledLimits.RankExclusion
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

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
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

structure LocalChartRequests where
  γ : ℝ
  γc : ℝ
  β₂ : ℝ
  Δ : ℝ
  σc : ℝ → ℝ → ℝ
  ε : ℝ → ℝ → ℝ
  μ : ℝ → ℝ → ℝ
  τ : ℝ → ℝ → ℝ
  s : ℝ → ℝ → ℝ
  b' : ℝ → ℝ → ℝ
  s' : ℝ → ℝ → ℝ
  Λ : ℝ → ℝ → ℝ
  b : ℝ → ℝ → ℝ
  σs : ℝ → ℝ → ℝ
  vs : ℝ → ℝ → ℝ
  β₁ : ℝ → ℝ → ℝ
  ζ : ℝ → ℝ → ℝ
  cap : ℝ → ℝ → ℝ
  e : ℝ → ℝ → ℝ
  T : ℝ → ℝ → ℝ
  Lmax : ℝ → ℝ → ℝ → ℝ
  γ_pos : 0 < γ
  γc_pos : 0 < γc
  β₂_pos : 0 < β₂
  σc_pos : ∀ x y, 0 < σc x y
  ε_pos : ∀ x y, 0 < ε x y
  μ_pos : ∀ x y, 0 < μ x y
  τ_pos : ∀ x y, 0 < τ x y
  s_pos : ∀ x y, 0 < s x y
  b'_pos : ∀ x y, 0 < b' x y
  s'_pos : ∀ x y, 0 < s' x y
  Λ_pos : ∀ x y, 0 < Λ x y
  b_pos : ∀ x y, 0 < b x y
  σs_pos : ∀ x y, 0 < σs x y
  vs_pos : ∀ x y, 0 < vs x y
  β₁_pos : ∀ x y, 0 < β₁ x y
  ζ_pos : ∀ x y, 0 < ζ x y
  cap_pos : ∀ x y, 0 < cap x y
  e_pos : ∀ x y, 0 < e x y

structure LocalChartFamilyParameterAssignment (Rq : LocalChartRequests) where
  γ : ℝ
  βc : ℝ
  γc : ℝ
  β₂ : ℝ
  Δ : ℝ
  σc : ℝ
  ε : ℝ
  μ : ℝ
  τ : ℝ
  s : ℝ
  b' : ℝ
  s' : ℝ
  Λ : ℝ
  w : ℝ
  b : ℝ
  σs : ℝ
  vs : ℝ
  β : ℕ → ℝ
  ζ : ℝ
  cap : ℝ
  εr : ℝ
  Λz : ℝ
  T : ℝ
  e : ℝ
  γ_le : γ ≤ Rq.γ
  γc_le : γc ≤ Rq.γc
  β₂_le : β₂ ≤ Rq.β₂
  Δ_ge : Rq.Δ ≤ Δ
  σc_le : σc ≤ Rq.σc β₂ Δ
  ε_le : ε ≤ Rq.ε β₂ Δ
  μ_le : μ ≤ Rq.μ β₂ Δ
  τ_le : τ ≤ Rq.τ β₂ Δ
  s_le : s ≤ Rq.s β₂ Δ
  b'_le : b' ≤ Rq.b' β₂ Δ
  s'_le : s' ≤ Rq.s' β₂ Δ
  Λ_le : Λ ≤ Rq.Λ β₂ Δ
  b_le : b ≤ Rq.b β₂ Δ
  σs_le : σs ≤ Rq.σs β₂ Δ
  vs_le : vs ≤ Rq.vs β₂ Δ
  β₁_le : β 1 ≤ Rq.β₁ β₂ Δ
  ζ_le : ζ ≤ Rq.ζ β₂ Δ
  cap_eq : cap = Rq.cap β₂ Δ
  εr_lt_cap : εr < cap
  T_ge : Rq.T β₂ Δ ≤ T
  e_le : e ≤ Rq.e β₂ Δ
  γ_pos : 0 < γ
  γ_lt : γ < 1 / 10
  βc_pos : 0 < βc
  βc_lt : βc < γc / 1000
  γc_pos : 0 < γc
  γc_lt : γc < 1 / 100
  β_two : β 2 = β₂
  β₂_pos : 0 < β₂
  β₂_lt : β₂ < 1 / 100
  Δ_gt : 100 / β₂ < Δ
  σc_pos : 0 < σc
  ε_pos : 0 < ε
  ε_le8 : ε ≤ 1 / 10 ^ 8
  μ_pos : 0 < μ
  μ_le8 : μ ≤ 1 / 10 ^ 8
  τ_pos : 0 < τ
  s_pos : 0 < s
  b'_lt : b' < 1 / (1000000 * Δ)
  s'_lt : s' < 1 / (1000000 * Δ)
  s_lt_b' : s < b' / 100000
  s_lt_s' : s < s' / 100000
  Λ_pos : 0 < Λ
  ΔΛ_le : 100 * Δ * Λ ≤ 1 / 10 ^ 8
  w_pos : 0 < w
  b_pos : 0 < b
  b_lt : b < s / 100000
  b_inv : 100 * Δ < b⁻¹
  σs_pos : 0 < σs
  σs_le_one : σs ≤ 1 / 100
  vs_pos : 0 < vs
  β₁_pos : 0 < β 1
  β₁_lt : β 1 < ζ
  ζ_lt : ζ < 1
  β_three : β 3 ≤ threeSplittingExclusionThreshold.{0, 0}
  εr_pos : 0 < εr
  εr_lt : εr < 1 / 4
  Λz_pos : 0 < Λz
  T_Λz : 20 * Λz ≤ T
  e_pos : 0 < e
  e_lt : e < 1 / 40

theorem c14_sqrt_budget {γc ε Δ Λ τ : ℝ} (hγc : 0 < γc) (hε : ε ≤ γc / 16000)
    (hΔpos : 0 < Δ) (hΔ : 1008000 / (γc / 2000) ^ 2 ≤ Δ) (hΛ : 300 * Δ * Λ ≤ γc / 16000)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ (γc / 2000) ^ 2 / 10000) :
    2 * ε + 300 * Δ * Λ + Real.sqrt (504000 / Δ + 3780 * τ) < γc / 1000 := by
  have hK : 0 < (γc / 2000) ^ 2 := by positivity
  have h1 : 504000 / Δ ≤ (γc / 2000) ^ 2 / 2 := by
    rw [div_le_iff₀ hΔpos]
    have h := (div_le_iff₀ hK).mp hΔ
    nlinarith
  have h2 : 504000 / Δ + 3780 * τ < (γc / 2000) ^ 2 := by nlinarith
  have h3 : Real.sqrt (504000 / Δ + 3780 * τ) < γc / 2000 := by
    rw [show γc / 2000 = Real.sqrt ((γc / 2000) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by positivity) h2
  linarith

theorem c14_lambda {γc Δ Λ s' : ℝ} (hΔ : 0 < Δ)
    (h1 : Λ ≤ 1 / (10 ^ 12 * Δ)) (h2 : Λ ≤ γc / (4800000 * Δ))
    (h3 : Λ ≤ s' / (200000000 * Δ ^ 2)) (hs' : 0 < s') :
    Δ * Λ * 2000000 ≤ 1 / 100 ∧ Λ < 1 / (1000000 * Δ) ∧ 100 * Δ * Λ ≤ 1 / 1000000 ∧
      Λ < s' / (100000000 * Δ ^ 2) ∧ 100 * Δ * Λ ≤ 1 / 10 ^ 8 ∧ 300 * Δ * Λ ≤ γc / 16000 := by
  have hΔΛ : Δ * Λ ≤ 1 / 10 ^ 12 := by
    have := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  refine ⟨by nlinarith, ?_, by nlinarith, ?_, by nlinarith, ?_⟩
  · refine h1.trans_lt ?_
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    nlinarith
  · refine h3.trans_lt ?_
    rw [div_lt_div_iff_of_pos_left hs' (by positivity) (by positivity)]
    nlinarith
  · have := (le_div_iff₀ (by positivity)).mp h2
    nlinarith

theorem c14_tau_sqrt {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ≤ (ε ^ 2 / 5600) ^ 2) :
    140 * Real.sqrt τ < ε ^ 2 / 20 := by
  have h : Real.sqrt τ ≤ ε ^ 2 / 5600 := by
    rw [show ε ^ 2 / 5600 = Real.sqrt ((ε ^ 2 / 5600) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hτ
  have hε2 : 0 < ε ^ 2 := by positivity
  linarith

theorem c14_half_lt {x c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : x ≤ c / (2 * d)) :
    x < c / d := by
  refine h.trans_lt ?_
  rw [div_lt_div_iff_of_pos_left hc (by positivity) hd]
  linarith

theorem c14_b_inv {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 < Δ) (h : b ≤ 1 / (200 * Δ)) :
    100 * Δ < b⁻¹ := by
  have h' : 200 * Δ ≤ b⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb]
    rwa [one_div] at h
  linarith

end DifferentialGeometry.Geometry.Collapse
