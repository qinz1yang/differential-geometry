module

public import DifferentialGeometry.Geometry.Comparison.ComparisonRadius
public import DifferentialGeometry.Geometry.Comparison.CradleEnlargementThreeFifths
public import DifferentialGeometry.Topology.MetricSpace.BudgetAlmostMinimum
public import DifferentialGeometry.Topology.MetricSpace.IsometricBufferSegment

public section

set_option autoImplicit false

open Set Metric Filter Topology

namespace Metric.MinimizingHinge


theorem modelSide_ge_dist_of_complete_refined_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    {p q : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L))
    (H : MinimizingHinge p q) (hsum : dist H.center p + dist H.center q < 10 * L / 33) :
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
  have hr0L : r p < 10 * L / 33 :=
    (DifferentialGeometry.Geometry.Comparison.cappedEndpointComparisonRadius_le_armSum_of_bad_hinge hκ hM.le H hbad).trans_lt hsum
  have hsmallcomplete : IsComplete (closedBall p (((33 : ℝ) / 32) * r p / (1 - (11 : ℝ) / 16))) := by
    apply Metric.isComplete_closedBall_of_add_dist_le hcomplete
    rw [dist_self]
    norm_num
    nlinarith [hrpos p]
  have hlower : ∀ x ∈ closedBall p (((33 : ℝ) / 32) * r p / (1 - (11 : ℝ) / 16)),
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, c ≤ r y := by
    intro x hx
    obtain ⟨Ω, hΩ, hcomp, hxΩ⟩ := hlocal x
    obtain ⟨ρ, c, hρ, hc, hbound⟩ :=
      DifferentialGeometry.Geometry.Comparison.exists_uniform_cappedComparisonRadius_lower_bound hκ hM hΩ hcomp hxΩ
    refine ⟨c, hc, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x hρ] with y hy using hbound y hy
  obtain ⟨pstar, hpstar, hle, hminimum⟩ :=
    Metric.exists_relative_almost_minimum_with_budget (r := r) (o := p)
      (a := (33 : ℝ) / 32) (θ := (11 : ℝ) / 16)
      (by norm_num) (by norm_num) (by norm_num) hrpos
      hsmallcomplete hlower
  have hstarM : r pstar < M := hle.trans_lt hr0M
  let ℓ := 65 * r pstar / 64
  have hℓ : 0 < ℓ := by
    have hstarpos := hrpos pstar
    dsimp only [ℓ]
    positivity
  have hbuffer : dist pstar p + 3 * ℓ ≤ L := by
    norm_num at hpstar
    dsimp only [ℓ]
    nlinarith [hrpos p, hrpos pstar]
  have hsegments (x y : X) (hx : x ∈ ball pstar ℓ) (hy : y ∈ ball pstar ℓ) :=
    Metric.exists_isometric_segment_in_ball_of_recentered_complete_buffer
      hcurves hℓ hcomplete hbuffer hx hy
  have hnear (y : X) (hy : y ∈ ball pstar ℓ) : 2 * ℓ / 3 < r y := by
    have hd : dist pstar y ≤ ((33 : ℝ) / 32) * r pstar := by
      have ht : dist y pstar < ℓ := hy
      rw [dist_comm y pstar] at ht
      dsimp only [ℓ] at ht
      nlinarith [hrpos pstar]
    have hm := hminimum y hd
    norm_num at hm
    dsimp only [ℓ]
    nlinarith [hrpos pstar]
  have hshort (y : X) (hy : y ∈ ball pstar ℓ) : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ y (2 * ℓ / 3) :=
    DifferentialGeometry.Geometry.Comparison.endpointHingeComparison_of_lt_cappedRadius hM.le (hnear y hy)
  have henlarge : DifferentialGeometry.Geometry.Comparison.endpointHingeComparison κ pstar ℓ := by
    apply DifferentialGeometry.Geometry.Comparison.endpointHingeComparison_enlarge hκ hℓ
      (hshort pstar (by simpa only [mem_ball, dist_self] using hℓ)) hshort
    · intro y hy z hz
      have hzball : z ∈ ball pstar ℓ :=
        (le_add_of_nonneg_right (dist_nonneg (x := z) (y := y))).trans_lt hz
      obtain ⟨η, hη, hη0, hηp, _⟩ := hsegments z pstar hzball
        (by simpa only [mem_ball, dist_self] using hℓ)
      obtain ⟨σ, hσ, hσ0, hσq, _⟩ := hsegments z y hzball hy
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


theorem comparisonAngle_le_of_complete_refined_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ DifferentialGeometry.Geometry.Comparison.fourPointComparison κ Ω ∧ z ∈ Ω)
    {p q : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L))
    (H : MinimizingHinge p q) (hsum : dist H.center p + dist H.center q < 10 * L / 33)
    (ha : 0 < dist H.center p) (hb : 0 < dist H.center q) :
    DifferentialGeometry.Geometry.Comparison.comparisonAngleNegCurvature κ (dist H.center p) (dist H.center q) (dist p q) ≤ H.germAngle κ :=
  (H.comparisonAngle_le_iff_dist_le_modelSide hκ ha hb).mpr
    (modelSide_ge_dist_of_complete_refined_budget_buffer hκ hcurves hlocal hcomplete H hsum)

end Metric.MinimizingHinge

namespace DifferentialGeometry.Geometry.Comparison

theorem endpointHingeComparison_of_complete_refined_budget_buffer
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] {κ : ℝ} (hκ : 0 ≤ κ)
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (hlocal : ∀ z : X, ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω)
    {p : X} {L : ℝ} (hcomplete : IsComplete (closedBall p L)) :
    endpointHingeComparison κ p (10 * L / 33) := by
  intro x R S γ β hR hS hsum hγend hγrad hβrad hγmin hβmin
  have ha : dist x p = R := by simpa only [hγend] using hγrad R ⟨hR, le_rfl⟩
  have hb : dist x (β S) = S := hβrad S ⟨hS, le_rfl⟩
  obtain ⟨H, hcenter, hangle⟩ := MinimizingHinge.exists_hinge_of_germs
    (κ := κ) hR hS hγend rfl hγrad hβrad hγmin hβmin
  have ht := H.comparisonAngle_le_of_complete_refined_budget_buffer hκ hcurves hlocal hcomplete
    (by rw [hcenter, ha, hb]; exact hsum)
    (by rw [hcenter, ha]; exact hR) (by rw [hcenter, hb]; exact hS)
  rwa [hcenter, ha, hb, hangle] at ht

end DifferentialGeometry.Geometry.Comparison
