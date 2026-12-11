module

public import DifferentialGeometry.Analysis.ODE.HyperbolicMidpoint
public import DifferentialGeometry.Geometry.Comparison.ComparisonRadius
public import DifferentialGeometry.Geometry.Comparison.CradleEnlargementThreeFifths
public import DifferentialGeometry.Geometry.Comparison.LongShortMidpoint
public import DifferentialGeometry.Topology.MetricSpace.BudgetAlmostMinimum
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallCompleteness
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallGeometry
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallLength
public import DifferentialGeometry.Topology.MetricSpace.PerimeterBufferSegment

public section

section

set_option autoImplicit false

open Set Metric Filter Topology

namespace Metric.MinimizingHinge


theorem modelSide_ge_dist_of_complete_perimeter_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    {p q : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L))
    (H : MinimizingHinge p q) (hsum : dist H.center p + dist H.center q < 79 * L / 202) :
    dist p q ≤ H.modelSide κ := by
  by_contra hn
  have hbad : H.modelSide κ < dist p q := lt_of_not_ge hn
  let M := dist H.center p + dist H.center q + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let r : X → ℝ := fun x => DifferentialGeometry.Geometry.Comparison.cappedEndpointComparisonRadius κ x M
  have hrpos (x : X) : 0 < r x := by
    obtain ⟨Ω, hΩ, hcomp, hx⟩ := hlocal x
    exact DifferentialGeometry.Geometry.Comparison.cappedEndpointComparisonRadius_pos_of_local_fourPointComparison hκ hM hΩ hcomp hx
  have hr0M : r p < M :=
    (DifferentialGeometry.Geometry.Comparison.cappedEndpointComparisonRadius_le_armSum_of_bad_hinge hκ hM.le H hbad).trans_lt (by
      dsimp only [M]
      linarith)
  have hr0L : r p < 79 * L / 202 :=
    (DifferentialGeometry.Geometry.Comparison.cappedEndpointComparisonRadius_le_armSum_of_bad_hinge hκ hM.le H hbad).trans_lt hsum
  have hsmallcomplete : IsComplete (closedBall p (((101 : ℝ) / 100) * r p / (1 - (121 : ℝ) / 200))) := by
    apply Metric.isComplete_closedBall_of_add_dist_le hcomplete
    rw [dist_self]
    norm_num
    nlinarith [hrpos p]
  have hlower : ∀ x ∈ closedBall p (((101 : ℝ) / 100) * r p / (1 - (121 : ℝ) / 200)),
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, c ≤ r y := by
    intro x hx
    obtain ⟨Ω, hΩ, hcomp, hxΩ⟩ := hlocal x
    obtain ⟨ρ, c, hρ, hc, hbound⟩ :=
      DifferentialGeometry.Geometry.Comparison.exists_uniform_cappedComparisonRadius_lower_bound hκ hM hΩ hcomp hxΩ
    refine ⟨c, hc, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy using hbound y hy
  obtain ⟨pstar, hpstar, hle, hminimum⟩ :=
    Metric.exists_relative_almost_minimum_with_budget (r := r) (o := p)
      (a := (101 : ℝ) / 100) (θ := (121 : ℝ) / 200)
      (by norm_num) (by norm_num) (by norm_num) hrpos
      hsmallcomplete hlower
  have hstarM : r pstar < M := hle.trans_lt hr0M
  let ℓ := 201 * r pstar / 200
  have hℓ : 0 < ℓ := by
    have hstarpos := hrpos pstar
    dsimp only [ℓ]
    positivity
  have hbuffer : dist pstar p + ℓ ≤ L := by
    norm_num at hpstar
    dsimp only [ℓ]
    nlinarith [hrpos p, hrpos pstar]
  have hstarcomplete : IsComplete (closedBall pstar ℓ) :=
    Metric.isComplete_closedBall_of_add_dist_le hcomplete hbuffer
  let : LocallyCompactSpace (ball pstar ℓ) := isOpen_ball.locallyCompactSpace
  have hnear (y : X) (hy : y ∈ ball pstar ℓ) : 3 * ℓ / 5 < r y := by
    have hd : dist pstar y ≤ ((101 : ℝ) / 100) * r pstar := by
      have ht : dist y pstar < ℓ := hy
      rw [dist_comm y pstar] at ht
      dsimp only [ℓ] at ht
      nlinarith [hrpos pstar]
    have hm := hminimum y hd
    norm_num at hm
    dsimp only [ℓ]
    nlinarith [hrpos pstar]
  have hshort (y : X) (hy : y ∈ ball pstar ℓ) : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ y (3 * ℓ / 5) :=
    DifferentialGeometry.Geometry.Comparison.endpointHingeComparison_of_lt_cappedRadius hM.le (hnear y hy)
  have henlarge : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ pstar ℓ := by
    apply DifferentialGeometry.Geometry.Comparison.endpointHingeComparison_enlarge_three_fifths hκ hℓ
      (hshort pstar (by simpa only [mem_ball, dist_self] using hℓ)) hshort
    · intro y hy z hz
      have hleft : (dist z pstar + dist pstar pstar + dist z pstar) / 2 < ℓ := by
        rw [dist_self]
        linarith [dist_nonneg (x := z) (y := y)]
      have hright : (dist z pstar + dist y pstar + dist z y) / 2 < ℓ := by
        have ht := dist_triangle y z pstar
        rw [dist_comm y z] at ht
        linarith
      obtain ⟨η, hη, hη0, hηp, _⟩ :=
        Metric.exists_isometric_segment_in_closedBall_of_half_perimeter_lt
          hcurves pstar hstarcomplete hleft
      obtain ⟨σ, hσ, hσ0, hσq, _⟩ :=
        Metric.exists_isometric_segment_in_closedBall_of_half_perimeter_lt
          hcurves pstar hstarcomplete hright
      exact ⟨⟨z, η, σ, hη, hσ, hη0, hσ0, hηp, hσq⟩, rfl⟩
    · intro z hz
      exact hlocal z
  have hcap : min ℓ M ≤ r pstar :=
    DifferentialGeometry.Geometry.Comparison.le_cappedEndpointComparisonRadius (le_min hℓ.le hM.le) (min_le_right _ _)
      (henlarge.mono (min_le_left _ _))
  have hgreater : r pstar < min ℓ M := lt_min (by
    dsimp only [ℓ]
    nlinarith [hrpos pstar]) hstarM
  exact (not_lt_of_ge hcap) hgreater

end Metric.MinimizingHinge

namespace Metric.MinimizingHinge


theorem comparisonAngle_le_of_complete_perimeter_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    {p q : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L))
    (H : MinimizingHinge p q) (hsum : dist H.center p + dist H.center q < 79 * L / 202)
    (ha : 0 < dist H.center p) (hb : 0 < dist H.center q) :
    DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) (dist H.center q) (dist p q) ≤ H.germAngle κ :=
  (H.comparisonAngle_le_iff_dist_le_modelSide hκ ha hb).mpr
    (modelSide_ge_dist_of_complete_perimeter_budget_buffer hκ hcurves hlocal hcomplete H hsum)

end Metric.MinimizingHinge

namespace DifferentialGeometry.Geometry.Comparison

theorem endpointHingeComparison_of_complete_perimeter_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    {p : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L)) :
    endpointHingeComparison κ p (79 * L / 202) := by
  intro x R S γ β hR hS hsum hγend hγrad hβrad hγmin hβmin
  have ha : dist x p = R := by simpa only [hγend] using hγrad R ⟨hR, le_rfl⟩
  have hb : dist x (β S) = S := hβrad S ⟨hS, le_rfl⟩
  obtain ⟨H, hcenter, hangle⟩ := MinimizingHinge.exists_hinge_of_germs
    (κ := κ) hR hS hγend rfl hγrad hβrad hγmin hβmin
  have ht := H.comparisonAngle_le_of_complete_perimeter_budget_buffer hκ hcurves hlocal hcomplete
    (by rw [hcenter, ha, hb]; exact hsum)
    (by rw [hcenter, ha]; exact hR) (by rw [hcenter, hb]; exact hS)
  rwa [hcenter, ha, hb, hangle] at ht

end DifferentialGeometry.Geometry.Comparison

end

section

set_option autoImplicit false

open Set Metric Real Topology

namespace DifferentialGeometry.Geometry.Comparison

theorem exists_cosh_midpoint_of_expanded_intrinsic_8_buffer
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
    (hσmem : ∀ s, σ s ∈ closedBall o (3 * R / 2)) {z : X} (hz : z ∈ closedBall o (3 * R / 2))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) A)
    (hdist : dist z (σ ⟨t, ⟨ht.1.le, ht.2.le⟩⟩) < 5 * R / 2) :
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
    have hd : dist z o ≤ 3 * R / 2 := hz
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
      (by have hd : dist z o ≤ 3 * R / 2 := hz; change dist z o ≤ 3 * R / 2; linarith)
      (hσmem s)
  have hc : @IsComplete U m.toUniformSpace (@closedBall U m.toPseudoMetricSpace z' (129 * R / 20)) :=
    isComplete_intrinsicBall_closedBall hcurves o (by positivity) z' (by
      change dist z o + 129 * R / 20 < 8 * R
      have hd : dist z o ≤ 3 * R / 2 := hz
      linarith)
  have hcurvesU := fun (a b : U) (ε : ℝ) (hε : 0 < ε) =>
    intrinsicBallMetricSpace_arbitrarily_short_curves hcurves o (by positivity : 0 < 8 * R) a b hε
  have hcmp : @endpointHingeComparison U m κ z' (10191 * R / 4040) := by
    have h := @endpointHingeComparison_of_complete_perimeter_budget_buffer U m hlocally κ
      hκ.le hcurvesU hlocal z' (129 * R / 20) hc
    convert h using 1; ring
  let t' : Icc (0 : ℝ) A := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
  have hD : @dist U m.toDist (σ' t') z' < 5 * R / 2 := by rw [@dist_comm U m.toPseudoMetricSpace, hdist_eq]; exact hdist
  have hgap : 0 < 10191 * R / 4040 - @dist U m.toDist (σ' t') z' := by linarith
  obtain ⟨h, hh, hsmall⟩ := exists_between
    (lt_min ht.1 (lt_min (sub_pos.mpr ht.2) hgap))
  have hleft : h ≤ t := (hsmall.trans_le (min_le_left _ _)).le
  have hright : t + h ≤ A := by
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hsum : @dist U m.toDist (σ' t') z' + h < 10191 * R / 4040 := by
    have h := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let lcb := @IsOpen.locallyCompactSpace U m.toUniformSpace.toTopologicalSpace hlocally
      (@ball U m.toPseudoMetricSpace z' (129 * R / 20)) (@isOpen_ball U m.toPseudoMetricSpace _ _)
  obtain ⟨τ, hτ, hτ0, hτend, _⟩ :=
    @exists_isometric_segment_in_closedBall_of_half_perimeter_lt U m hcurvesU z'
      (129 * R / 20) lcb hc (σ' t') z' (by
        rw [@dist_self U m.toPseudoMetricSpace]
        linarith)
  have hmid := @cosh_midpoint_le_of_endpoint_comparison U m κ A (10191 * R / 4040) t h
    hκ hA σ' hσiso t'.property hh hleft hright z' hcmp hsum τ hτ hτ0 hτend (hlocal (σ' t'))
  have hminus : t - h ∈ Icc (0 : ℝ) A := ⟨by linarith, by linarith [ht.2]⟩
  have hplus : t + h ∈ Icc (0 : ℝ) A := ⟨by linarith [ht.1], hright⟩
  rw [IccExtend_of_mem hA σ' hminus, IccExtend_of_mem hA σ' hplus,
    hdist_eq, hdist_eq, hdist_eq] at hmid
  refine ⟨h, hh, hleft, hright, ?_⟩
  rw [IccExtend_of_mem hA σ hminus, IccExtend_of_mem hA σ hplus,
    IccExtend_of_mem hA σ t'.property]
  exact hmid

end DifferentialGeometry.Geometry.Comparison

end

set_option autoImplicit false

open Set Metric Real Topology
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Geometry.Comparison

theorem hyperbolicInterpolate_le_of_expanded_intrinsic_8_buffer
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
    {A : ℝ} (hA : 0 < A) (σ : Icc (0 : ℝ) A → X) (hσ : Isometry σ)
    (hσmem : ∀ s, σ s ∈ closedBall o (3 * R / 2)) {z : X} (hz : z ∈ closedBall o (3 * R / 2))
    (hzero : dist z (σ ⟨0, ⟨le_rfl, hA.le⟩⟩) ≤ 5 * R / 2)
    (hend : dist z (σ ⟨A, ⟨hA.le, le_rfl⟩⟩) ≤ 5 * R / 2) :
    ∀ t ∈ Icc (0 : ℝ) A,
      hyperbolicInterpolate (sqrt κ) A
        (cosh (sqrt κ * dist z (σ ⟨0, ⟨le_rfl, hA.le⟩⟩)))
        (cosh (sqrt κ * dist z (σ ⟨A, ⟨hA.le, le_rfl⟩⟩))) t ≤
        cosh (sqrt κ * dist z (IccExtend hA.le σ t)) := by
  let f : ℝ → ℝ := fun t => cosh (sqrt κ * dist z (IccExtend hA.le σ t))
  have hk : 0 < sqrt κ := sqrt_pos.mpr hκ
  have hσc : Continuous (IccExtend hA.le σ) := (continuous_IccExtend_iff (h := hA.le)).mpr hσ.continuous
  have hf : ContinuousOn f (Icc (0 : ℝ) A) := by
    exact (continuous_cosh.comp (continuous_const.mul (continuous_const.dist hσc))).continuousOn
  have hzero' : f 0 ≤ cosh (sqrt κ * (5 * R / 2)) := by
    dsimp only [f]
    rw [IccExtend_left]
    apply cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hk.le dist_nonneg), abs_of_pos (mul_pos hk (by positivity))]
    exact mul_le_mul_of_nonneg_left hzero hk.le
  have hend' : f A ≤ cosh (sqrt κ * (5 * R / 2)) := by
    dsimp only [f]
    rw [IccExtend_right]
    apply cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hk.le dist_nonneg), abs_of_pos (mul_pos hk (by positivity))]
    exact mul_le_mul_of_nonneg_left hend hk.le
  have hall := hyperbolicInterpolate_le_of_local_midpoint hk hA hf (by
    intro t ht hbad
    change 0 < t ∧ t < A at ht
    have hbound : hyperbolicInterpolate (sqrt κ) A (f 0) (f A) t ≤
        cosh (sqrt κ * (5 * R / 2)) :=
      (hyperbolicInterpolate_le_max hk.le hA
        ((zero_le_one.trans (one_le_cosh _)).trans (le_max_left _ _)) ⟨ht.1.le, ht.2.le⟩).trans
        (max_le hzero' hend')
    have hdt : dist z (σ ⟨t, ⟨ht.1.le, ht.2.le⟩⟩) < 5 * R / 2 := by
      have hd := cosh_lt_cosh.mp (hbad.trans_le hbound)
      rw [IccExtend_of_mem hA.le σ ⟨ht.1.le, ht.2.le⟩,
        abs_of_nonneg (mul_nonneg hk.le dist_nonneg), abs_of_pos (mul_pos hk (by positivity))] at hd
      exact (mul_lt_mul_iff_right₀ hk).mp hd
    obtain ⟨h, hh, hl, hr, hmid⟩ := exists_cosh_midpoint_of_expanded_intrinsic_8_buffer
      hcurves o hκ hR hlocal hA.le σ hσ hσmem hz ht hdt
    exact ⟨h, hh, ⟨by linarith, by linarith [ht.2]⟩,
      ⟨by linarith [ht.1], hr⟩, hmid⟩)
  intro t ht
  simpa only [f, IccExtend_left, IccExtend_right] using hall t ht

end DifferentialGeometry.Geometry.Comparison
