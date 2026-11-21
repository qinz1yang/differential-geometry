module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction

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

structure LocalChartFamilyCollarScaleParameters extends LocalChartFamilyCircleParameters where
  γc : ℝ
  γc_pos : 0 < γc
  γc_lt : γc < 1 / 100

def LocalChartFamilyCollarParameters.toGc (q : LocalChartFamilyCollarParameters) : LocalChartFamilyCollarScaleParameters where
  toLocalChartFamilyCircleParameters := q.toLocalChartFamilyCircleParameters
  γc := q.γc
  γc_pos := q.γc_pos
  γc_lt := q.γc_lt

structure LocalChartFamilyCollarScaleToleranceBounds where
  γ : LocalChartFamilyTolerances → ℝ
  γc : LocalChartFamilyCircleParameters → ℝ
  βc : LocalChartFamilyCircleParameters → ℝ
  β₂ : LocalChartFamilyCollarScaleParameters → ℝ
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

def LocalChartFamilyCollarScaleToleranceBounds.toStagedRequests (R : LocalChartFamilyCollarScaleToleranceBounds) : LocalChartFamilyToleranceBounds where
  γ := R.γ
  γc := R.γc
  βc := R.βc
  β₂ p := R.β₂ p.toGc
  Δ := R.Δ
  σc := R.σc
  ε := R.ε
  μ := R.μ
  τ := R.τ
  s := R.s
  b' := R.b'
  s' := R.s'
  Λ := R.Λ
  w := R.w
  b := R.b
  σs := R.σs
  vs := R.vs
  ζ := R.ζ
  β₁ := R.β₁
  cap := R.cap
  T := R.T
  e := R.e
  Lmax := R.Lmax
  γ_pos := R.γ_pos
  γc_pos := R.γc_pos
  βc_pos := R.βc_pos
  β₂_pos p := R.β₂_pos p.toGc
  σc_pos := R.σc_pos
  ε_pos := R.ε_pos
  μ_pos := R.μ_pos
  τ_pos := R.τ_pos
  s_pos := R.s_pos
  b'_pos := R.b'_pos
  s'_pos := R.s'_pos
  Λ_pos := R.Λ_pos
  w_pos := R.w_pos
  b_pos := R.b_pos
  σs_pos := R.σs_pos
  vs_pos := R.vs_pos
  ζ_pos := R.ζ_pos
  β₁_pos := R.β₁_pos
  cap_pos := R.cap_pos
  e_pos := R.e_pos

protected def LocalChartFamilyCollarScaleToleranceBounds.trivial : LocalChartFamilyCollarScaleToleranceBounds where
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

def LocalChartFamilyCollarScaleToleranceBounds.inf (R₁ R₂ : LocalChartFamilyCollarScaleToleranceBounds) : LocalChartFamilyCollarScaleToleranceBounds where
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

theorem LocalChartFamilyCollarScaleToleranceBounds.toToleranceBounds_inf (R₁ R₂ : LocalChartFamilyCollarScaleToleranceBounds) :
    (R₁.inf R₂).toStagedRequests = R₁.toStagedRequests.inf R₂.toStagedRequests :=
  rfl

def LocalChartFamilyToleranceBounds.withEarlyβ₂ (R : LocalChartFamilyToleranceBounds) (r : LocalChartFamilyCollarScaleParameters → ℝ)
    (hr : ∀ p, 0 < r p) : LocalChartFamilyCollarScaleToleranceBounds where
  γ := R.γ
  γc := R.γc
  βc := R.βc
  β₂ := r
  Δ := R.Δ
  σc := R.σc
  ε := R.ε
  μ := R.μ
  τ := R.τ
  s := R.s
  b' := R.b'
  s' := R.s'
  Λ := R.Λ
  w := R.w
  b := R.b
  σs := R.σs
  vs := R.vs
  ζ := R.ζ
  β₁ := R.β₁
  cap := R.cap
  T := R.T
  e := R.e
  Lmax := R.Lmax
  γ_pos := R.γ_pos
  γc_pos := R.γc_pos
  βc_pos := R.βc_pos
  β₂_pos := hr
  σc_pos := R.σc_pos
  ε_pos := R.ε_pos
  μ_pos := R.μ_pos
  τ_pos := R.τ_pos
  s_pos := R.s_pos
  b'_pos := R.b'_pos
  s'_pos := R.s'_pos
  Λ_pos := R.Λ_pos
  w_pos := R.w_pos
  b_pos := R.b_pos
  σs_pos := R.σs_pos
  vs_pos := R.vs_pos
  ζ_pos := R.ζ_pos
  β₁_pos := R.β₁_pos
  cap_pos := R.cap_pos
  e_pos := R.e_pos

theorem LocalChartFamilyToleranceBounds.Meets.of_withEarlyβ₂ {R : LocalChartFamilyToleranceBounds} {r : LocalChartFamilyCollarScaleParameters → ℝ}
    {hr : ∀ p, 0 < r p} (hle : ∀ q : LocalChartFamilyCollarParameters, r q.toGc ≤ R.β₂ q) {P : LocalChartFamilyParameters}
    (h : (R.withEarlyβ₂ r hr).toStagedRequests.Meets P) : R.Meets P where
  γ_le := h.γ_le
  γc_le := h.γc_le
  βc_le := h.βc_le
  β₂_le := h.β₂_le.trans (hle _)
  Δ_ge := h.Δ_ge
  σc_le := h.σc_le
  ε_le := h.ε_le
  μ_le := h.μ_le
  τ_le := h.τ_le
  s_le := h.s_le
  b'_le := h.b'_le
  s'_le := h.s'_le
  Λ_le := h.Λ_le
  w_le := h.w_le
  b_le := h.b_le
  σs_le := h.σs_le
  vs_le := h.vs_le
  ζ_le := h.ζ_le
  β₁_le := h.β₁_le
  cap_le := h.cap_le
  T_ge := h.T_ge
  e_le := h.e_le

def c14β₂Value (Rq : LocalChartFamilyCollarScaleToleranceBounds) (p : LocalChartFamilyCollarScaleParameters) : ℝ :=
  min p.β₀ (min (Rq.β₂ p) (min (1 / 10000000) (p.γT / 20)))

theorem c14β₂Value_pos (Rq : LocalChartFamilyCollarScaleToleranceBounds) (p : LocalChartFamilyCollarScaleParameters) :
    0 < c14β₂Value Rq p := by
  have := p.β₀_pos
  have := p.γT_pos
  have := Rq.β₂_pos p
  unfold c14β₂Value
  positivity

theorem exists_collar_parameter_refinement (p : LocalChartFamilyCircleParameters) (r₁ : LocalChartFamilyCollarScaleParameters → ℝ) (hr₁ : ∀ g, 0 < r₁ g)
    {r₂ : ℝ} (hr₂ : 0 < r₂)
    {Q : ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ βc γc : ℝ, 0 < βc → βc < γc / 1000 → 0 < γc → γc < 1 / 100 →
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ Q βc γc σ₀ Δ₀) :
    ∃ q : LocalChartFamilyCollarParameters, q.toLocalChartFamilyCircleParameters = p ∧ q.βc ≤ r₁ q.toGc ∧ q.γc ≤ r₂ ∧
      Q q.βc q.γc q.σ₀ q.Δ₀ := by
  have hγc : 0 < min r₂ (1 / 200) := by positivity
  have hγc1 : min r₂ (1 / 200) < 1 / 100 := (min_le_right _ _).trans_lt (by norm_num)
  let g : LocalChartFamilyCollarScaleParameters :=
    { toLocalChartFamilyCircleParameters := p
      γc := min r₂ (1 / 200)
      γc_pos := hγc
      γc_lt := hγc1 }
  have hr₁g := hr₁ g
  have hβc : 0 < min (r₁ g) (min r₂ (1 / 200) / 2000) := by positivity
  have hβcγ : min (r₁ g) (min r₂ (1 / 200) / 2000) < min r₂ (1 / 200) / 1000 :=
    (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨σ₀, hσ₀, Δ₀, hΔ₀, hQ⟩ := h _ _ hβc hβcγ hγc hγc1
  exact ⟨{
    toLocalChartFamilyCircleParameters := p
    βc := min (r₁ g) (min r₂ (1 / 200) / 2000)
    γc := min r₂ (1 / 200)
    σ₀ := σ₀
    Δ₀ := Δ₀
    βc_pos := hβc
    βc_lt := hβcγ
    γc_pos := hγc
    γc_lt := hγc1
    σ₀_pos := hσ₀
    Δ₀_pos := hΔ₀ }, rfl, min_le_left _ _, min_le_left _ _, hQ⟩

theorem exists_exclusion_parameter_refinement (p : LocalChartFamilyCollarParameters) {r : ℝ} (hr : 0 < r) {Q : ℝ → ℝ → Prop}
    (h : ∀ β₂ Δ : ℝ, 0 < β₂ → β₂ ≤ p.β₀ → β₂ < 1 / 100 → 100 / β₂ < Δ → p.Δ₀ ≤ Δ → Q β₂ Δ) :
    ∃ q : LocalChartFamilyExclusionParameters, q.toLocalChartFamilyCollarParameters = p ∧ q.β₂ ≤ r ∧
      q.β₂ = min p.β₀ (min r (min (1 / 10000000) (p.γT / 20))) ∧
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
    rfl, (min_le_right _ _).trans (min_le_left _ _), rfl, fun Δ hΔ hΔ₀ => ?_⟩
  exact h _ Δ hβ (min_le_left _ _) hβ1 hΔ hΔ₀

end DifferentialGeometry.Geometry.Collapse

section

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

def shortBufferStagedRequests : LocalChartFamilyCollarScaleToleranceBounds :=
  { LocalChartFamilyCollarScaleToleranceBounds.trivial with Δ := fun _ => 1200 }

end DifferentialGeometry.Geometry.Collapse

end

section

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

theorem LocalChartFamilyScaleParameters.short_buffer_bounds (p : LocalChartFamilyScaleParameters) :
    1 ≤ p.Δ ∧ 1200 ≤ p.Δ ∧ 1000000 ≤ p.Δ ∧ p.β₂⁻¹ < p.Δ ∧ p.Δ₀ ≤ p.Δ := by
  have h6 := p.Δ_gt6
  have hβ := p.β₂_pos
  have hinv : p.β₂⁻¹ ≤ 100 / p.β₂ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hβ.le
  exact ⟨by linarith, by linarith, h6.le, hinv.trans_lt p.Δ_gt, p.Δ₀_le⟩

end DifferentialGeometry.Geometry.Collapse

end

section

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

theorem LocalChartFamilyScaleParameters.meets_short_buffer_request (p : LocalChartFamilyScaleParameters) :
    shortBufferStagedRequests.Δ p.toLocalChartFamilyExclusionParameters ≤ p.Δ :=
  p.short_buffer_bounds.2.1

end DifferentialGeometry.Geometry.Collapse

end

section

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

theorem ClosedStaticChoices.short_buffer_bounds {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    {st : ClosedStage D} (la : ClosedStaticChoices D T st) :
    1 ≤ la.excl.Δ ∧ 1200 ≤ la.excl.Δ ∧ 1000000 < la.excl.Δ ∧ la.excl.β₂⁻¹ < la.excl.Δ := by
  have h := la.Δ_gt
  have h6 : (10 : ℝ) ^ 6 < la.excl.Δ := (le_max_left _ _).trans_lt h
  have h100 : 100 / la.excl.β₂ < la.excl.Δ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h
  have hβ := la.β₂_pos
  have hinv : la.excl.β₂⁻¹ ≤ 100 / la.excl.β₂ := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hβ.le
  norm_num at h6
  exact ⟨by linarith, by linarith, h6, hinv.trans_lt h100⟩

end DifferentialGeometry.Geometry.Collapse

end

section

open Filter Set

namespace DifferentialGeometry.Geometry.Collapse

theorem LocalChartFamilyParameters.short_buffer_parameter_bounds (P : LocalChartFamilyParameters) (Rq : LocalChartFamilyToleranceBounds) {V : ℝ}
    (hV : P.T ≤ V) :
    0 ≤ P.Λ ∧ 1200 ≤ P.Δ ∧ P.μ ≤ 1 / 100 ∧ P.τ ≤ 1 / 100 ∧
      1000000 * P.Δ * P.Λ < 1 / 100000 ∧
      4 * (10 + 2 * (2000000 * P.Δ) + P.Δ / 3) ≤ c14Lmax Rq P V ∧ P.e < 1 / 40 ∧
      1600 * (1000000 * P.Δ) ≤ P.T := by
  have hb := P.short_buffer_bounds
  have hL := c14Lmax_gt Rq P V
  have hT := P.T_Δ
  have hΔ := P.Δ_gt6
  refine ⟨P.Λ_pos.le, hb.2.1, P.μ_le.trans (by norm_num), P.tau_le_one_over_ten_pow_thirty.trans (by norm_num), P.LΛ_lt,
    ?_, P.e_lt, hT⟩
  nlinarith

end DifferentialGeometry.Geometry.Collapse

end

