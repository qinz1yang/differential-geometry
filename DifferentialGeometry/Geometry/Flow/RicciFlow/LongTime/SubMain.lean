module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularInterchange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalNeckTopScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SubWindow

@[expose] public section

section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_tracedRegion_constants {A rbar C C2 ct T₀ B : ℝ} (hA1 : 1 ≤ A) (hrbar : 0 < rbar) (hCpos : 0 < C)
    (hC2 : 1 ≤ C2) (hct : 0 ≤ ct) (hT₀ : 0 < T₀) :
    ∃ A' Cb Q κ₀ K Λs τs τ₁ τ₂ C₁ T : ℝ,
      A' = A + rbar ^ 2 ∧ A < A' ∧ 1 ≤ A' ∧ Cb = ct + 1 ∧ 0 < Cb ∧ ct ≤ Cb ∧
      Q = 32 * C2 * A' ∧ 0 < Q ∧ κ₀ = 1 / (10 * (Q + 1)) ∧ 0 < κ₀ ∧
      K = C * Q * κ₀ ^ 2 / 4 ∧ 0 < K ∧ 1 ≤ Λs ∧ 2 * (9 * K) < Λs ^ 2 ∧
      0 < τs ∧ Real.exp (9 * K * τs) < 2 ∧ τ₁ = 1 / (64 * Cb * A') ∧ 0 < τ₁ ∧
      τ₂ = τs * κ₀ ^ 2 / 4 ∧ 0 < τ₂ ∧ τ₂ ≤ τ₁ ∧
      1 ≤ C₁ ∧ 8 * A' + 1 ≤ C₁ ∧ 2 * Λs / κ₀ ≤ C₁ ∧
      T₀ ≤ T ∧ 2 * (B + 1) ≤ T ∧ 2 * (τ₁ + τ₂) * rbar ^ 2 ≤ T ∧ 0 < T := by
  have hA0 : 0 < A := by linarith
  obtain ⟨A', hA'def⟩ : ∃ A' : ℝ, A' = A + rbar ^ 2 := ⟨_, rfl⟩
  have hA'1 : 1 ≤ A' := by nlinarith [sq_nonneg rbar]
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = ct + 1 := ⟨_, rfl⟩
  have hCb : 0 < Cb := by rw [hCbdef]; positivity
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 32 * C2 * A' := ⟨_, rfl⟩
  have hQ : 0 < Q := by rw [hQdef]; positivity
  obtain ⟨κ₀, hκdef⟩ : ∃ κ₀ : ℝ, κ₀ = 1 / (10 * (Q + 1)) := ⟨_, rfl⟩
  have hκ : 0 < κ₀ := by rw [hκdef]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C * Q * κ₀ ^ 2 / 4 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  obtain ⟨Λs, hΛsdef⟩ : ∃ Λs : ℝ, Λs = Real.sqrt (18 * K) + 1 := ⟨_, rfl⟩
  have hΛs1 : 1 ≤ Λs := by rw [hΛsdef]; linarith [Real.sqrt_nonneg (18 * K)]
  have hΛsK : 2 * (9 * K) < Λs ^ 2 := by
    have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 18 * K)
    rw [hΛsdef]; nlinarith [Real.sqrt_nonneg (18 * K)]
  obtain ⟨τs, hτsdef⟩ : ∃ τs : ℝ, τs = min (Real.log 2 / (18 * K + 1)) (4 / (64 * Cb * A' * κ₀ ^ 2)) :=
    ⟨_, rfl⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hτs : 0 < τs := by rw [hτsdef]; exact lt_min (by positivity) (by positivity)
  have hτs1 : τs ≤ Real.log 2 / (18 * K + 1) := hτsdef ▸ min_le_left _ _
  have hτs2 : τs ≤ 4 / (64 * Cb * A' * κ₀ ^ 2) := hτsdef ▸ min_le_right _ _
  have hexp : Real.exp (9 * K * τs) < 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 18 * K + 1)).mp hτs1
    have hkt : 0 < K * τs := mul_pos hK hτs
    have : 9 * K * τs < Real.log 2 := by nlinarith
    exact (Real.exp_lt_exp.mpr this).trans_eq (Real.exp_log (by norm_num))
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ₁ : ℝ, τ₁ = 1 / (64 * Cb * A') := ⟨_, rfl⟩
  have hτ₁ : 0 < τ₁ := by rw [hτ₁def]; positivity
  obtain ⟨τ₂, hτ₂def⟩ : ∃ τ₂ : ℝ, τ₂ = τs * κ₀ ^ 2 / 4 := ⟨_, rfl⟩
  have hτ₂ : 0 < τ₂ := by rw [hτ₂def]; positivity
  have hτ₂le : τ₂ ≤ τ₁ := by
    rw [hτ₂def, hτ₁def]
    have h := mul_le_mul_of_nonneg_right hτs2 (by positivity : 0 ≤ κ₀ ^ 2 / 4)
    calc τs * κ₀ ^ 2 / 4 = τs * (κ₀ ^ 2 / 4) := by ring
      _ ≤ 4 / (64 * Cb * A' * κ₀ ^ 2) * (κ₀ ^ 2 / 4) := h
      _ = 1 / (64 * Cb * A') := by field_simp
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = max (2 * Λs / κ₀) (8 * A' + 1) := ⟨_, rfl⟩
  have hC₁1 : 1 ≤ C₁ := by rw [hC₁def]; exact le_max_of_le_right (by linarith)
  have hC₁A : 8 * A' + 1 ≤ C₁ := hC₁def ▸ le_max_right _ _
  have hC₁Λ : 2 * Λs / κ₀ ≤ C₁ := hC₁def ▸ le_max_left _ _
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = max (max T₀ (2 * (B + 1))) (2 * (τ₁ + τ₂) * rbar ^ 2) + 1 := ⟨_, rfl⟩
  have hTT₀ : T₀ ≤ T := by rw [hTdef]; linarith [le_max_left (max T₀ (2 * (B + 1))) (2 * (τ₁ + τ₂) * rbar ^ 2), le_max_left T₀ (2 * (B + 1))]
  have hTB : 2 * (B + 1) ≤ T := by rw [hTdef]; linarith [le_max_left (max T₀ (2 * (B + 1))) (2 * (τ₁ + τ₂) * rbar ^ 2), le_max_right T₀ (2 * (B + 1))]
  have hTL : 2 * (τ₁ + τ₂) * rbar ^ 2 ≤ T := by rw [hTdef]; linarith [le_max_right (max T₀ (2 * (B + 1))) (2 * (τ₁ + τ₂) * rbar ^ 2)]
  have hT : 0 < T := by rw [hTdef]; linarith [le_max_left (max T₀ (2 * (B + 1))) (2 * (τ₁ + τ₂) * rbar ^ 2), le_max_left T₀ (2 * (B + 1))]
  have hAA' : A < A' := by rw [hA'def]; nlinarith [sq_pos_of_pos hrbar]
  have hCbC : ct ≤ Cb := by rw [hCbdef]; linarith
  exact ⟨A', Cb, Q, κ₀, K, Λs, τs, τ₁, τ₂, C₁, T, hA'def, hAA', hA'1, hCbdef, hCb, hCbC, hQdef, hQ, hκdef, hκ,
    hKdef, hK, hΛs1, hΛsK, hτs, hexp, hτ₁def, hτ₁, hτ₂def, hτ₂, hτ₂le, hC₁1, hC₁A, hC₁Λ, hTT₀, hTB, hTL, hT⟩

end DifferentialGeometry.RicciFlow.LongTime

end

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.VolumeComparison DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow
open scoped NNReal Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_backwardPointTrace_isTracedRegion_of_lower_sectional_bound_and_noncollapsed_ball {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hscale : ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((Hp.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((Hp.records n i).static b).witness.metric
          (((Hp.records n i).static b).witness.cap z)) :
  ∃ ε C₁ K τ₁ τ₂ Λ T κ₀ : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < τ₁ ∧ 0 < τ₂ ∧
    τ₁ + τ₂ ≤ Λ ∧ 0 < T ∧ 0 < κ₀ ∧
    ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ (u : Icc (0 : ℝ) (sliceTowerHistory s).horizon), T ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
    (0 < (u : ℝ) ∧ (u : ℝ) ∉ F.observation.eventTimes) →
    ∀ (x0 : ((sliceTowerHistory s).stageAt u).Carrier) (r0 : ℝ), 0 < r0 →
      r0 ≤ Hp.parameters.neckRadius u →
      (∀ m (i : Fin (F.tower.history m).eventCount),
        (F.tower.history m).time i.succ ∈ Icc ((u : ℝ) - Λ * r0 ^ 2) u →
        ∀ h, C₁ * (Hp.records m i).nominalRadius h ≤ r0) →
      (∀ q ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) x0 r0,
        SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) q (-(r0 ^ 2)⁻¹)) →
      (∀ z ∈ riemannianBallOf ((sliceTowerHistory s).stageMetric
          ((sliceTowerHistory s).activeStage u) u) x0 (r0 / 2),
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ r0 / 2 →
          ENNReal.ofReal ((1 - ε) * euclideanUnitBallVolume 3 * ρ ^ 3) ≤
            ballVolume ((sliceTowerHistory s).stageMetric
              ((sliceTowerHistory s).activeStage u) u) z ρ) →
      ∃ (a : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hat : a ≤ u)
        (X : BackwardPointTrace (sliceTowerHistory s)
          ((sliceTowerHistory s).activeStage a) ((sliceTowerHistory s).activeStage u)
          ((sliceTowerHistory s).activeStage_mono hat) x0),
        (a : ℝ) = (u : ℝ) - τ₁ * r0 ^ 2 ∧
        ∀ (w : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (haw : a ≤ w) (hwu : w ≤ u),
          (sliceTowerHistory s).isTracedRegion w
            (X.point ((sliceTowerHistory s).activeStage w)
              ((sliceTowerHistory s).activeStage_mono haw)
              ((sliceTowerHistory s).activeStage_mono hwu))
            (κ₀ * r0) (τ₂ * r0 ^ 2) (K * (r0 ^ 2)⁻¹) := by
  obtain ⟨A, hA1, hAtop⟩ := top_scalar_le Hp
  obtain ⟨C, hCpos, hCrm⟩ := rm_bound_prefix Hp
  obtain ⟨T₀, hT₀, hδT⟩ := eventually_recent_cutoff_accuracy Hp hdec
  have hκrc : 0 < Hp.parameters.recenterConstant := by
    linarith [Hp.parameters.recenterConstant_ge_four]
  obtain ⟨B, hB⟩ := hdec (1 / (2 * Hp.parameters.recenterConstant)) (by positivity)
  obtain ⟨rbar, hrbardef⟩ : ∃ rbar : ℝ, rbar = Hp.parameters.neckRadius 0 := ⟨_, rfl⟩
  have hrbar : 0 < rbar := hrbardef ▸ Hp.parameters.neckRadius_pos 0 le_rfl
  have hA0 : 0 < A := by linarith
  obtain ⟨A', Cb, Q, κ₀, K, Λs, τs, τ₁, τ₂, C₁, T, hA'def, hAA', hA'1, hCbdef, hCb, hCbC, hQdef, hQ,
    hκdef, hκ, hKdef, hK, hΛs1, hΛsK, hτs, hexp, hτ₁def, hτ₁, hτ₂def, hτ₂, hτ₂le, hC₁1, hC₁A, hC₁Λ,
    hTT₀, hTB, hTL, hT⟩ := exists_tracedRegion_constants (B := B) hA1 hrbar hCpos Hp.C2_ge_one Ctime.coe_nonneg hT₀
  refine ⟨1 / 2, C₁, C * Q, τ₁, τ₂, τ₁ + τ₂, T, κ₀, by norm_num, le_rfl, hC₁1, mul_pos hCpos hQ, hτ₁, hτ₂,
    le_rfl, hT, hκ, ?_⟩
  intro s hsT u hTu hus ⟨hu0, hunev⟩ x0 r0 hr0 hrad hnom hsec hvol
  have hr0rbar : r0 ≤ rbar := hrbardef ▸ hrad.trans
    (Hp.radius_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0.le) hu0.le)
  have hr02 : r0 ^ 2 ≤ rbar ^ 2 := pow_le_pow_left₀ hr0.le hr0rbar 2
  have hr0A : r0 ^ 2 ≤ A' := by rw [hA'def]; linarith
  have hr2 : 0 < r0 ^ 2 := by positivity
  have hLu : (τ₁ + τ₂) * r0 ^ 2 ≤ (u : ℝ) / 2 := by
    have := mul_le_mul_of_nonneg_left hr02 (by positivity : 0 ≤ τ₁ + τ₂)
    nlinarith [hTL, hTu]
  have hrcI : ∀ t : ℝ, (u : ℝ) / 2 < t → Hp.parameters.recenterConstant * δ t ≤ 1 / 2 := by
    intro t ht
    have hBt : B < t := by linarith
    calc Hp.parameters.recenterConstant * δ t
        ≤ Hp.parameters.recenterConstant * (1 / (2 * Hp.parameters.recenterConstant)) :=
          mul_le_mul_of_nonneg_left (hB t hBt).le hκrc.le
      _ = 1 / 2 := by field_simp
  exact exists_backwardPointTrace_isTracedRegion_of_scalarBound Hp hP2 hscale hCrm hA0 hAA' hA'1 hCb hCbC hτ₁def hQdef hQ hκdef hκ hKdef hK
    hΛs1 hΛsK hτs hexp hτ₂def hτ₂ hτ₂le hC₁A hC₁Λ s u hu0 hus
    ((regular_iff_slice hu0 hus).mpr hunev) x0 hr0 hrad hr0A hLu hrcI
    (hAtop s u hus x0 hr0 hrad (ε := 1 / 2) (by norm_num) hvol) (hδT u (hTT₀.trans hTu)) hnom

end DifferentialGeometry.RicciFlow.LongTime
