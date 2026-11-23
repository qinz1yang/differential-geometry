module

public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import DifferentialGeometry.Geometry.Comparison.EndpointHingeComparison
public import DifferentialGeometry.Topology.MetricSpace.SegmentExtension
public import DifferentialGeometry.Geometry.Comparison.RefinedBudgetInteriorComparison
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallCompleteness
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallGeometry
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallLength

@[expose] public section

set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

private theorem cosh_sum_le_of_adjacent_germs
    {X : Type*} [MetricSpace X] {κ T L h : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hh : 0 < h)
    {u z : X} {β γminus γplus : ℝ → X}
    (hcmp : endpointHingeComparison κ z T) (hsum : L + h < T) (hβend : β L = z)
    (hβrad : ∀ s ∈ Ioc (0 : ℝ) L, dist u (β s) = s)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) L, ∀ t ∈ Ioc (0 : ℝ) L,
      dist (β s) (β t) = |s - t|)
    (hmrad : ∀ s ∈ Ioc (0 : ℝ) h, dist u (γminus s) = s)
    (hpmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ t ∈ Ioc (0 : ℝ) h,
      dist (γplus s) (γplus t) = |s - t|)
    (hprad : ∀ s ∈ Ioc (0 : ℝ) h, dist u (γplus s) = s)
    (hmmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ t ∈ Ioc (0 : ℝ) h,
      dist (γminus s) (γminus t) = |s - t|)
    (hopp : ∀ s ∈ Ioc (0 : ℝ) h, ∀ t ∈ Ioc (0 : ℝ) h,
      dist (γplus s) (γminus t) = s + t)
    (hlocal : ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ u ∈ Ω) :
    cosh (sqrt κ * dist z (γminus h)) + cosh (sqrt κ * dist z (γplus h)) ≤
      2 * cosh (sqrt κ * h) * cosh (sqrt κ * L) := by
  let A : Fin 3 → ℝ := ![h, L, h]
  let γ : Fin 3 → ℝ → X := ![γminus, β, γplus]
  have hA : ∀ j, 0 < A j := by intro j; fin_cases j <;> assumption
  have hrad : ∀ j, ∀ s ∈ Ioc (0 : ℝ) (A j), dist u (γ j s) = s := by
    intro j; fin_cases j
    · exact hmrad
    · exact hβrad
    · exact hprad
  have hmin : ∀ j, ∀ s ∈ Ioc (0 : ℝ) (A j), ∀ t ∈ Ioc (0 : ℝ) (A j),
      dist (γ j s) (γ j t) = |s - t| := by
    intro j; fin_cases j
    · exact hmmin
    · exact hβmin
    · exact hpmin
  obtain ⟨Ω, hΩ, hcomp, hu⟩ := hlocal
  have hang := germComparisonAngle_adjacent_sum_le_pi_of_local_fourPointComparison
    hκ.le hA hΩ hcomp hu hrad hmin 0 1 2 hopp
  change germComparisonAngle κ γminus β + germComparisonAngle κ β γplus ≤ Real.pi at hang
  rw [germComparisonAngle_comm κ γminus β] at hang
  have hm := hcmp u L h β γminus hL hh hsum hβend hβrad hmrad hβmin hmmin
  have hp := hcmp u L h β γplus hL hh hsum hβend hβrad hprad hβmin hpmin
  have hcos : 0 ≤ cos (comparisonAngleNegCurvature κ L h (dist z (γminus h))) +
      cos (comparisonAngleNegCurvature κ L h (dist z (γplus h))) := by
    have h := cos_le_cos_of_nonneg_of_le_pi
      (comparisonAngleNegCurvature_mem_Icc κ L h (dist z (γplus h))).1
      (by linarith [(comparisonAngleNegCurvature_mem_Icc κ L h (dist z (γminus h))).1] :
        Real.pi - comparisonAngleNegCurvature κ L h (dist z (γminus h)) ≤ Real.pi)
      (by linarith : comparisonAngleNegCurvature κ L h (dist z (γplus h)) ≤
        Real.pi - comparisonAngleNegCurvature κ L h (dist z (γminus h)))
    rw [cos_pi_sub] at h
    linarith
  have huz : dist u z = L := by simpa only [hβend] using hβrad L ⟨hL, le_rfl⟩
  have hum : dist u (γminus h) = h := hmrad h ⟨hh, le_rfl⟩
  have hup : dist u (γplus h) = h := hprad h ⟨hh, le_rfl⟩
  have hlom : |L - h| ≤ dist z (γminus h) := by
    simpa only [dist_comm z u, dist_comm (γminus h) u, huz, hum] using abs_dist_sub_le z (γminus h) u
  have hlop : |L - h| ≤ dist z (γplus h) := by
    simpa only [dist_comm z u, dist_comm (γplus h) u, huz, hup] using abs_dist_sub_le z (γplus h) u
  have hhim : dist z (γminus h) ≤ L + h := by
    simpa only [dist_comm z u, huz, hum] using dist_triangle z u (γminus h)
  have hhip : dist z (γplus h) ≤ L + h := by
    simpa only [dist_comm z u, huz, hup] using dist_triangle z u (γplus h)
  rw [cos_comparisonAngleNegCurvature_of_pos hκ hL hh hlom hhim,
    cos_comparisonAngleNegCurvature_of_pos hκ hL hh hlop hhip, ← add_div] at hcos
  have hden : 0 < sinh (sqrt κ * L) * sinh (sqrt κ * h) :=
    mul_pos (sinh_pos_iff.mpr (mul_pos (sqrt_pos.mpr hκ) hL))
      (sinh_pos_iff.mpr (mul_pos (sqrt_pos.mpr hκ) hh))
  have hn := (le_div_iff₀ hden).mp hcos
  rw [zero_mul] at hn
  nlinarith

theorem cosh_midpoint_le_of_endpoint_comparison
    {X : Type*} [MetricSpace X] {κ A T t h : ℝ} (hκ : 0 < κ) (hA : 0 ≤ A)
    (σ : Icc (0 : ℝ) A → X) (hσ : Isometry σ) (ht : t ∈ Icc (0 : ℝ) A)
    (hh : 0 < h) (hleft : h ≤ t) (hright : t + h ≤ A) {z : X}
    (hcmp : endpointHingeComparison κ z T)
    (hsum : dist (σ ⟨t, ht⟩) z + h < T)
    (τ : Icc (0 : ℝ) (dist (σ ⟨t, ht⟩) z) → X) (hτ : Isometry τ)
    (hτ0 : τ ⟨0, ⟨le_rfl, dist_nonneg⟩⟩ = σ ⟨t, ht⟩)
    (hτend : τ ⟨dist (σ ⟨t, ht⟩) z, ⟨dist_nonneg, le_rfl⟩⟩ = z)
    (hlocal : ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ σ ⟨t, ht⟩ ∈ Ω) :
    cosh (sqrt κ * dist z (IccExtend hA σ (t - h))) +
      cosh (sqrt κ * dist z (IccExtend hA σ (t + h))) ≤
      2 * cosh (sqrt κ * h) * cosh (sqrt κ * dist z (σ ⟨t, ht⟩)) := by
  let u := σ ⟨t, ht⟩
  let L := dist u z
  let β : ℝ → X := IccExtend dist_nonneg τ
  let γminus : ℝ → X := fun s => IccExtend hA σ (t - s)
  let γplus : ℝ → X := fun s => IccExtend hA σ (t + s)
  have hmrad : ∀ s ∈ Ioc (0 : ℝ) h, dist u (γminus s) = s := by
    intro s hs
    exact hσ.IccExtend_backward_radial ht ⟨hs.1.le, by linarith [hs.2]⟩
  have hprad : ∀ s ∈ Ioc (0 : ℝ) h, dist u (γplus s) = s := by
    intro s hs
    exact hσ.IccExtend_forward_radial ht ⟨hs.1.le, by linarith [hs.2]⟩
  by_cases hz : u = z
  · have hm := hmrad h ⟨hh, le_rfl⟩
    have hp := hprad h ⟨hh, le_rfl⟩
    change _ ≤ 2 * cosh (sqrt κ * h) * cosh (sqrt κ * dist z u)
    rw [hz, dist_self, mul_zero, cosh_zero, mul_one]
    change cosh (sqrt κ * dist z (γminus h)) + cosh (sqrt κ * dist z (γplus h)) ≤ _
    rw [hz] at hm hp
    rw [hm, hp]
    linarith
  have hL : 0 < L := dist_pos.mpr hz
  have hβrad : ∀ s ∈ Ioc (0 : ℝ) L, dist u (β s) = s := by
    intro s hs
    have h := hτ.IccExtend_forward_radial (h := 0) ⟨le_rfl, dist_nonneg⟩
      (s := s) (by simpa only [sub_zero] using (show s ∈ Icc (0 : ℝ) L from ⟨hs.1.le, hs.2⟩))
    simpa only [zero_add, hτ0] using h
  have hβmin : ∀ s ∈ Ioc (0 : ℝ) L, ∀ v ∈ Ioc (0 : ℝ) L,
      dist (β s) (β v) = |s - v| := by
    intro s hs v hv
    exact hτ.dist_IccExtend dist_nonneg ⟨hs.1.le, hs.2⟩ ⟨hv.1.le, hv.2⟩
  have hmmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ v ∈ Ioc (0 : ℝ) h,
      dist (γminus s) (γminus v) = |s - v| := by
    intro s hs v hv
    exact hσ.IccExtend_backward_dist ht ⟨hs.1.le, by linarith [hs.2]⟩
      ⟨hv.1.le, by linarith [hv.2]⟩
  have hpmin : ∀ s ∈ Ioc (0 : ℝ) h, ∀ v ∈ Ioc (0 : ℝ) h,
      dist (γplus s) (γplus v) = |s - v| := by
    intro s hs v hv
    exact hσ.IccExtend_forward_dist ht ⟨hs.1.le, by linarith [hs.2]⟩
      ⟨hv.1.le, by linarith [hv.2]⟩
  have hopp : ∀ s ∈ Ioc (0 : ℝ) h, ∀ v ∈ Ioc (0 : ℝ) h,
      dist (γplus s) (γminus v) = s + v := by
    intro s hs v hv
    exact hσ.IccExtend_opposite_dist ht ⟨hs.1.le, by linarith [hs.2]⟩
      ⟨hv.1.le, by linarith [hv.2]⟩
  have hbend : β L = z := by
    change IccExtend dist_nonneg τ (dist u z) = z
    rw [IccExtend_right, hτend]
  simpa only [u, L, γminus, γplus, dist_comm (σ ⟨t, ht⟩) z] using
    cosh_sum_le_of_adjacent_germs hκ hL hh hcmp hsum hbend hβrad hβmin
      hmrad hpmin hprad hmmin hopp hlocal

end DifferentialGeometry.Geometry.Comparison.Toponogov

section

set_option autoImplicit false

open Set Metric Real Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_cosh_midpoint_of_intrinsic_8_buffer
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (o : X) {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    [LocallyCompactSpace (ball o (8 * R))]
    (hlocal : ∀ z : ball o (8 * R), ∃ Ω : Set (ball o (8 * R)),
      @IsOpen (ball o (8 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o (8 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)) κ Ω ∧ z ∈ Ω)
    {A : ℝ} (hA : 0 ≤ A) (σ : Icc (0 : ℝ) A → X) (hσ : Isometry σ)
    (hσmem : ∀ s, σ s ∈ closedBall o (3 * R / 2)) {z : X} (hz : z ∈ closedBall o R)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) A)
    (hdist : dist z (σ ⟨t, ⟨ht.1.le, ht.2.le⟩⟩) < 2 * R) :
    ∃ h : ℝ, 0 < h ∧ h ≤ t ∧ t + h ≤ A ∧
      cosh (sqrt κ * dist z (IccExtend hA σ (t - h))) +
        cosh (sqrt κ * dist z (IccExtend hA σ (t + h))) ≤
        2 * cosh (sqrt κ * h) * cosh (sqrt κ * dist z (IccExtend hA σ t)) := by
  let U := ball o (8 * R)
  let m := intrinsicBallMetricSpace hcurves o (by positivity : 0 < 8 * R)
  let σ' : Icc (0 : ℝ) A → U := fun s => ⟨σ s, by
    have hd : dist (σ s) o ≤ 3 * R / 2 := hσmem s
    change dist (σ s) o < 8 * R
    linarith⟩
  let z' : U := ⟨z, by
    have hd : dist z o ≤ R := hz
    change dist z o < 8 * R
    linarith⟩
  have hlocally := intrinsicBallMetricSpace_locallyCompact hcurves o (by positivity : 0 < 8 * R)
  have hσiso : @Isometry (Icc (0 : ℝ) A) U inferInstance m.toPseudoEMetricSpace σ' := by
    apply @Isometry.of_dist_eq (Icc (0 : ℝ) A) U inferInstance m.toPseudoMetricSpace
    intro s v
    rw [intrinsicBall_dist_eq_on_inner_closedBall hcurves o (by positivity) (a := σ' s) (b := σ' v)
      (by positivity : 0 < 3 * R / 2)
      (by rw [dist_self]; linarith : dist o o + 4 * (3 * R / 2) < 8 * R)
      (hσmem s) (hσmem v)]
    exact hσ.dist_eq s v
  have hdist_eq (s : Icc (0 : ℝ) A) : @dist U m.toDist z' (σ' s) = dist z (σ s) := by
    exact intrinsicBall_dist_eq_on_inner_closedBall hcurves o (by positivity) (a := z') (b := σ' s)
      (by positivity : 0 < 3 * R / 2)
      (by rw [dist_self]; linarith : dist o o + 4 * (3 * R / 2) < 8 * R)
      (by have hd : dist z o ≤ R := hz; change dist z o ≤ 3 * R / 2; linarith)
      (hσmem s)
  have hc : @IsComplete U m.toUniformSpace (@closedBall U m.toPseudoMetricSpace z' (27 * R / 4)) :=
    isComplete_intrinsicBall_closedBall hcurves o (by positivity) z' (by
      change dist z o + 27 * R / 4 < 8 * R
      have hd : dist z o ≤ R := hz
      linarith)
  have hcurvesU := fun (a b : U) (ε : ℝ) (hε : 0 < ε) =>
    intrinsicBallMetricSpace_arbitrarily_short_curves hcurves o (by positivity : 0 < 8 * R) a b hε
  have hcmp : @endpointHingeComparison U m κ z' (45 * R / 22) := by
    have h := @endpointHingeComparison_of_complete_refined_budget_buffer U m hlocally κ
      hκ.le hcurvesU hlocal z' (27 * R / 4) hc
    convert h using 1; ring
  let t' : Icc (0 : ℝ) A := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
  have hD : @dist U m.toDist (σ' t') z' < 2 * R := by rw [@dist_comm U m.toPseudoMetricSpace, hdist_eq]; exact hdist
  have hgap : 0 < 45 * R / 22 - @dist U m.toDist (σ' t') z' := by linarith
  obtain ⟨h, hh, hsmall⟩ := exists_between
    (lt_min ht.1 (lt_min (sub_pos.mpr ht.2) hgap))
  have hleft : h ≤ t := (hsmall.trans_le (min_le_left _ _)).le
  have hright : t + h ≤ A := by
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hsum : @dist U m.toDist (σ' t') z' + h < 45 * R / 22 := by
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨τ, hτ, hτ0, hτend, _⟩ :=
    @exists_isometric_segment_in_ball_of_recentered_complete_buffer U m hlocally
      hcurvesU z' z' (27 * R / 4) (9 * R / 4) (by positivity) hc
      (by rw [@dist_self U m.toPseudoMetricSpace]; linarith)
      (σ' t') z' (by change @dist U m.toDist (σ' t') z' < _; linarith)
      (by change @dist U m.toDist z' z' < _; rw [@dist_self U m.toPseudoMetricSpace]; positivity)
  have hmid := @cosh_midpoint_le_of_endpoint_comparison U m κ A (45 * R / 22) t h
    hκ hA σ' hσiso t'.property hh hleft hright z' hcmp hsum τ hτ hτ0 hτend (hlocal (σ' t'))
  have hminus : t - h ∈ Icc (0 : ℝ) A := ⟨by linarith, by linarith [ht.2]⟩
  have hplus : t + h ∈ Icc (0 : ℝ) A := ⟨by linarith [ht.1], hright⟩
  rw [IccExtend_of_mem hA σ' hminus, IccExtend_of_mem hA σ' hplus,
    hdist_eq, hdist_eq, hdist_eq] at hmid
  refine ⟨h, hh, hleft, hright, ?_⟩
  rw [IccExtend_of_mem hA σ hminus, IccExtend_of_mem hA σ hplus,
    IccExtend_of_mem hA σ t'.property]
  exact hmid

end DifferentialGeometry.Geometry.Comparison.Toponogov

end
