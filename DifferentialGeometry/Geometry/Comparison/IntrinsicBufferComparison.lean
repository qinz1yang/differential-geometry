module

public import DifferentialGeometry.Geometry.Comparison.InteriorBallComparison
public import DifferentialGeometry.Geometry.Comparison.IntrinsicLocalComparison
public import DifferentialGeometry.Geometry.Comparison.MetricTransfer
public import DifferentialGeometry.Geometry.Comparison.AngleShortening
public import DifferentialGeometry.Geometry.Comparison.ModelSide
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallCompleteness
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallGeometry
public import DifferentialGeometry.Topology.MetricSpace.IntrinsicBallLength
public import DifferentialGeometry.Topology.MetricSpace.RadialBall

@[expose] public section

set_option autoImplicit false

open Set Metric Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

section

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
variable (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
  ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
    eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
variable (o : X) {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R)
variable [LocallyCompactSpace (ball o (256 * R))]
variable (hlocal : ∀ z : ball o (256 * R), ∃ Ω : Set (ball o (256 * R)),
  @IsOpen (ball o (256 * R))
      (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)).toUniformSpace.toTopologicalSpace Ω ∧
  @fourPointComparison (ball o (256 * R))
      (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)) κ Ω ∧ z ∈ Ω)

include hcurves hκ hR hlocal

theorem endpointHingeComparison_intrinsic_256_buffer
    {p : ball o (256 * R)} (hp : (p : X) ∈ ball o (4 * R)) :
    @endpointHingeComparison (ball o (256 * R))
      (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)) κ p (10 * R) := by
  let m := intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)
  have hc := isComplete_intrinsicBall_closedBall hcurves o
    (by positivity : 0 < 256 * R) p (r := 200 * R) (by
      have hd : dist (p : X) o < 4 * R := hp
      linarith)
  have ht := @endpointHingeComparison_of_complete_interior_buffer (ball o (256 * R))
    m (intrinsicBallMetricSpace_locallyCompact hcurves o (by positivity)) κ hκ
    (fun a b ε hε => intrinsicBallMetricSpace_arbitrarily_short_curves hcurves o
      (by positivity) a b hε) hlocal p (200 * R) hc
  convert ht using 1; ring

theorem fourPointComparison_intrinsic_two_ball_of_256_buffer :
    @fourPointComparison (ball o (256 * R))
      (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)) κ
      (@ball (ball o (256 * R))
        (intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)).toPseudoMetricSpace
        ⟨o, by simpa only [mem_ball, dist_self] using (by positivity : 0 < 256 * R)⟩
        (2 * R)) := by
  let m := intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)
  let p : ball o (256 * R) :=
    ⟨o, by simpa only [mem_ball, dist_self] using (by positivity : 0 < 256 * R)⟩
  have hc := isComplete_intrinsicBall_closedBall hcurves o
    (by positivity : 0 < 256 * R) p (r := 200 * R)
    (by change dist o o + 200 * R < 256 * R; rw [dist_self]; linarith)
  exact @fourPointComparison_ball_of_complete_buffer (ball o (256 * R)) m
    (intrinsicBallMetricSpace_locallyCompact hcurves o (by positivity)) κ hκ
    (fun a b ε hε => intrinsicBallMetricSpace_arbitrarily_short_curves hcurves o
      (by positivity) a b hε) hlocal p (200 * R) (2 * R) (by positivity) hc (by linarith)

theorem fourPointComparison_ambient_two_ball_of_intrinsic_256_buffer :
    fourPointComparison κ (ball o (2 * R)) := by
  let m := intrinsicBallMetricSpace hcurves o (by positivity : 0 < 256 * R)
  let p : ball o (256 * R) :=
    ⟨o, by simpa only [mem_ball, dist_self] using (by positivity : 0 < 256 * R)⟩
  let s := @ball (ball o (256 * R)) m.toPseudoMetricSpace p (2 * R)
  have hLip := intrinsicBallMetricSpace_lipschitzWith_coe hcurves o
    (by positivity : 0 < 256 * R)
  have hmem (a : ball o (256 * R)) (ha : a ∈ s) : (a : X) ∈ closedBall o (2 * R) := by
    have hd := @LipschitzWith.dist_le_mul (ball o (256 * R)) X
      m.toPseudoMetricSpace _ 1 _ hLip a p
    simp only [NNReal.coe_one, one_mul] at hd
    exact (hd.trans_lt ha).le
  have heq := intrinsicBall_ball_image hcurves o (by positivity : 0 < 256 * R)
    (by positivity : 0 < 2 * R) (by linarith : 4 * (2 * R) < 256 * R)
  change (fun y : ball o (256 * R) => (y : X)) '' s = ball o (2 * R) at heq
  rw [← heq]
  apply (@fourPointComparison_image_iff_of_dist_eq X (ball o (256 * R)) _ m κ
    (fun y => (y : X)) s ?_).mpr
  · exact fourPointComparison_intrinsic_two_ball_of_256_buffer hcurves o hκ hR hlocal
  · intro a ha b hb
    exact (intrinsicBall_dist_eq_on_inner_closedBall hcurves o (by positivity)
      (by positivity : 0 < 2 * R)
      (by rw [dist_self]; linarith : dist o o + 4 * (2 * R) < 256 * R)
      (hmem a ha) (hmem b hb)).symm

theorem fourPointComparison_ambient_ball_of_intrinsic_256_buffer :
    fourPointComparison κ (ball o R) :=
  (fourPointComparison_ambient_two_ball_of_intrinsic_256_buffer hcurves o hκ hR hlocal).mono
    (ball_subset_ball (by linarith))

theorem point_on_side_of_intrinsic_256_buffer
    {q u x z : X} (hq : q ∈ ball o (2 * R)) (hu : u ∈ ball o (2 * R))
    (hx : x ∈ ball o (2 * R)) (hz : z ∈ ball o (2 * R))
    (hparts : dist q x = dist q u + dist u x) :
    modelSideNegCurvature κ (dist q u) (dist q z)
      (comparisonAngleNegCurvature κ (dist q x) (dist q z) (dist x z)) ≤ dist u z :=
  modelSideNegCurvature_point_on_side_le_dist hκ
    (fourPointComparison_ambient_two_ball_of_intrinsic_256_buffer hcurves o hκ hR hlocal)
    hq hu hx hz hparts

theorem radial_point_on_side_of_intrinsic_256_buffer
    {q u x z : X} (hq : q ∈ ball o (R / 2))
    (hx : x ∈ closedBall o R) (hz : z ∈ closedBall o R)
    (hparts : dist q x = dist q u + dist u x) :
    modelSideNegCurvature κ (dist q u) (dist q z)
      (comparisonAngleNegCurvature κ (dist q x) (dist q z) (dist x z)) ≤ dist u z := by
  exact point_on_side_of_intrinsic_256_buffer hcurves o hκ hR hlocal
    ((show dist q o < R / 2 from hq).trans_le (by linarith))
    (mem_two_ball_of_radial_between hq hx hparts)
    ((show dist x o ≤ R from hx).trans_lt (by linarith))
    ((show dist z o ≤ R from hz).trans_lt (by linarith)) hparts

theorem independent_radial_monotonicity_of_intrinsic_256_buffer
    {q : X} {A B : ℝ} {γ β : ℝ → X} (hq : q ∈ ball o (R / 2))
    (hγend : γ A ∈ closedBall o R) (hβend : β B ∈ closedBall o R)
    (hγrad : ∀ s ∈ Ioc (0 : ℝ) A, dist q (γ s) = s)
    (hβrad : ∀ t ∈ Ioc (0 : ℝ) B, dist q (β t) = t)
    (hγmin : ∀ s ∈ Ioc (0 : ℝ) A, ∀ t ∈ Ioc (0 : ℝ) A,
      dist (γ s) (γ t) = |s - t|)
    (hβmin : ∀ s ∈ Ioc (0 : ℝ) B, ∀ t ∈ Ioc (0 : ℝ) B,
      dist (β s) (β t) = |s - t|) :
    DifferentialGeometry.Toponogov.CoordinatewiseNonincreasingOn A B
      (fun s t => comparisonAngleNegCurvature κ s t (dist (γ s) (β t))) :=
  comparisonAngleNegCurvature_antitone_on_segments hκ
    (fourPointComparison_ambient_two_ball_of_intrinsic_256_buffer hcurves o hκ hR hlocal)
    ((show dist q o < R / 2 from hq).trans_le (by linarith))
    hγrad hβrad hγmin hβmin
    (radial_germ_mem_two_ball hq hγend hγrad hγmin)
    (radial_germ_mem_two_ball hq hβend hβrad hβmin)

end

theorem fourPointComparison_two_ball_of_local_256_buffer
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (o : X) {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R)
    [LocallyCompactSpace (ball o (256 * R))]
    (hlocal : ∀ z ∈ ball o (256 * R),
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison κ Ω ∧ z ∈ Ω) :
    fourPointComparison κ (ball o (2 * R)) := by
  apply fourPointComparison_ambient_two_ball_of_intrinsic_256_buffer hcurves o hκ hR
  intro z
  exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves o
    (by positivity : 0 < 256 * R) z).mpr (hlocal z z.property)

end DifferentialGeometry.Geometry.Comparison.Toponogov
