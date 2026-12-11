module

public import DifferentialGeometry.Topology.Manifold.BallChartOrientation
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalProjection
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ProjectiveHeight
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

def rp3Hemisphere : TopologicalSpace.Opens sphereW.Carrier :=
  ⟨{x | 0 < sphereHeight x}, isOpen_lt continuous_const contMDiff_sphereHeight.continuous⟩

theorem rp3Cover_injOn (x x' : sphereW.Carrier) (hx : 0 < sphereHeight x)
    (hx' : 0 < sphereHeight x') (h : rp3Cover x = rp3Cover x') : x = x' := by
  have h1 : SphericalSpaceFormGroup.antipodal.projection x.down =
      SphericalSpaceFormGroup.antipodal.projection x'.down := congrArg ULift.down h
  rcases DifferentialGeometry.Topology.eq_or_eq_neg_of_antipodal_projection_eq x.down x'.down h1 with h2 | h2
  · exact ULift.ext (Subtype.ext h2.symm)
  · exfalso
    have h3 : sphereHeight x' = -sphereHeight x := by
      unfold sphereHeight spherePoint
      rw [h2, inner_neg_left]
    linarith

theorem rp3Cover_neg (x : sphereW.Carrier) :
    rp3Cover (ULift.up (-spherePoint x)) = rp3Cover x :=
  congrArg ULift.up (DifferentialGeometry.Topology.antipodal_projection_neg (spherePoint x))

theorem sphereHeight_neg (x : sphereW.Carrier) :
    sphereHeight (ULift.up (-spherePoint x) : sphereW.Carrier) = -sphereHeight x := by
  unfold sphereHeight
  change ⟪((-spherePoint x : sphere (0 : E4) 1) : E4), spherePole⟫_ℝ = _
  rw [coe_neg_sphere, inner_neg_left]

theorem neg_stereo_gt_iff_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    4 / 5 < -((r ^ 2 - 4) / (r ^ 2 + 4)) ↔ r < 2 / 3 := by
  have hpos : 0 < r ^ 2 + 4 := by positivity
  rw [show -((r ^ 2 - 4) / (r ^ 2 + 4)) = (4 - r ^ 2) / (r ^ 2 + 4) by ring, lt_div_iff₀ hpos]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

def rp3SphereChart : BallChart 3 (𝓡 3) sphereW.Carrier :=
  (⟨cycleBallAmbient true, by rw [cycleBallAmbient_source]; exact subset_univ _⟩ :
    BallChart 3 (𝓡 3) sphereW.Carrier).affine 0 (2 / 3) (by norm_num) (by norm_num)

theorem rp3SphereChart_apply (x : E3) :
    rp3SphereChart.chart x = cycleBallAmbient true ((2 / 3 : ℝ) • x) := by
  rw [rp3SphereChart, BallChart.affine_apply, zero_add]

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

theorem exists_rp3BallChart :
    ∃ d : BallChart 3 (𝓡 3) projectiveThreeSpaceLift.{0}.Carrier,
      ∀ x ∈ closedBall (0 : E3) 2,
        d.chart x = rp3Cover (cycleBallAmbient true ((2 / 3 : ℝ) • x)) := by
  have hU : ∀ x ∈ closedBall (0 : E3) 2, rp3SphereChart.chart x ∈ rp3Hemisphere := by
    intro x hx
    rw [rp3SphereChart_apply]
    change 0 < sphereHeight (cycleBallAmbient true ((2 / 3 : ℝ) • x))
    rw [sphereHeight_ambient_true]
    have hx2 : ‖x‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hx
    have hn : ‖(2 / 3 : ℝ) • x‖ ≤ 4 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    have h0 := norm_nonneg ((2 / 3 : ℝ) • x)
    have hneg : ‖(2 / 3 : ℝ) • x‖ ^ 2 - 4 < 0 := by nlinarith
    exact neg_pos.2 (div_neg_of_neg_of_pos hneg (by positivity))
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (fun u : rp3Hemisphere => rp3Cover u.val) :=
    isLocalDiffeomorph_comp (f := (Subtype.val : rp3Hemisphere → sphereW.Carrier))
      (g := rp3Cover) isLocalDiffeomorph_rp3Cover
      (isLocalDiffeomorph_subtype_val (I := 𝓡 3) rp3Hemisphere)
  have hinj : Injective (fun u : rp3Hemisphere => rp3Cover u.val) := fun u v h =>
    Subtype.ext (rp3Cover_injOn _ _ u.2 v.2 h)
  obtain ⟨d, -, -, hd⟩ := BallChart.exists_ballChart_of_open_embedding rp3SphereChart
    rp3Hemisphere _ hf hinj hU
  exact ⟨d, fun x hx => (hd x hx).trans (congrArg rp3Cover (rp3SphereChart_apply x))⟩

theorem rp3BallChart_image (d : BallChart 3 (𝓡 3) projectiveThreeSpaceLift.{0}.Carrier)
    (hd : ∀ x ∈ closedBall (0 : E3) 2,
      d.chart x = rp3Cover (cycleBallAmbient true ((2 / 3 : ℝ) • x))) :
    d.chart '' ball (0 : E3) 1 = {y | 16 / 25 < rp3Height2 y} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have hxc : x ∈ closedBall (0 : E3) 2 := by
      rw [mem_closedBall, dist_zero_right]
      linarith
    rw [hd x hxc]
    change 16 / 25 < sphereHeight (cycleBallAmbient true ((2 / 3 : ℝ) • x)) ^ 2
    rw [sphereHeight_ambient_true]
    have hn : ‖(2 / 3 : ℝ) • x‖ < 2 / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      linarith
    have h45 := (neg_stereo_gt_iff_of_nonneg (norm_nonneg ((2 / 3 : ℝ) • x))).2 hn
    nlinarith
  · intro hy
    obtain ⟨p, rfl⟩ := rp3Cover_surjective y
    have hp : 16 / 25 < sphereHeight p ^ 2 := hy
    obtain ⟨p', hp'c, hp'h⟩ : ∃ p' : sphereW.Carrier, rp3Cover p' = rp3Cover p ∧
        4 / 5 < sphereHeight p' := by
      rcases lt_or_gt_of_ne (show sphereHeight p ≠ 0 by
          intro h
          rw [h] at hp
          norm_num at hp) with hneg | hpos
      · refine ⟨ULift.up (-spherePoint p), rp3Cover_neg p, ?_⟩
        rw [sphereHeight_neg]
        nlinarith
      · exact ⟨p, rfl, by nlinarith⟩
    have hne : spherePoint p' ≠ -cycleBallPole := by
      intro h
      rw [sphereHeight_eq_neg_one_iff.2 h] at hp'h
      norm_num at hp'h
    obtain ⟨y', hy'⟩ := exists_ambient_true hne
    have hh : 4 / 5 < -((‖y'‖ ^ 2 - 4) / (‖y'‖ ^ 2 + 4)) := by
      rw [← sphereHeight_ambient_true, hy']
      exact hp'h
    have hr : ‖y'‖ < 2 / 3 := (neg_stereo_gt_iff_of_nonneg (norm_nonneg y')).1 hh
    refine ⟨(3 / 2 : ℝ) • y', ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith
    · have hxc : (3 / 2 : ℝ) • y' ∈ closedBall (0 : E3) 2 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith
      rw [hd _ hxc, smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul, hy', hp'c]

theorem exists_rp3OrientedBallChart :
    ∃ c : OrientedBallChart projectiveThreeSpaceLift.{0}.toClosedOrientedManifold,
      c.chart '' ball (0 : E3) 1 = {y | 16 / 25 < rp3Height2 y} := by
  obtain ⟨d, hd⟩ := exists_rp3BallChart
  have himg := rp3BallChart_image d hd
  rcases BallChart.exists_oriented d with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨c, ?_⟩
    rw [← himg]
    exact image_congr (fun x _ => hc x)
  · refine ⟨⟨c.reflect.toBallChart, fun x hx => ?_⟩, ?_⟩
    · exact (c.reflect.preserves_orientation x hx).trans (neg_neg _)
    · rw [← himg]
      have hset : (fun x : E3 => d.chart (-x)) '' ball (0 : E3) 1 = d.chart '' ball (0 : E3) 1 := by
        rw [show (fun x : E3 => d.chart (-x)) = d.chart ∘ Neg.neg from rfl, image_comp]
        congr 1
        ext z
        simp
      rw [← hset]
      exact image_congr (fun x _ => by rw [OrientedBallChart.reflect_apply, hc])

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end

section

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def rp3Chart : OrientedBallChart projectiveThreeSpaceLift.{0}.toClosedOrientedManifold :=
  Classical.choose exists_rp3OrientedBallChart

theorem rp3Chart_image :
    rp3Chart.chart '' ball (0 : E3) 1 = {y | 16 / 25 < rp3Height2 y} :=
  Classical.choose_spec exists_rp3OrientedBallChart

theorem rp3Core_range :
    range (Subtype.val : rp3Set → projectiveThreeSpaceLift.{0}.Carrier) =
      {x | x ∉ rp3Chart.chart '' ball (0 : E3) 1} := by
  rw [Subtype.range_coe, rp3Chart_image]
  ext y
  change rp3Defining y ≤ 0 ↔ ¬ 16 / 25 < rp3Height2 y
  unfold rp3Defining
  constructor
  · intro h
    linarith
  · intro h
    linarith [not_lt.1 h]

theorem rp3Set_ne_univ : rp3Set ≠ univ := by
  intro h
  have hmem : rp3Chart.chart 0 ∈ {y | 16 / 25 < rp3Height2 y} := by
    rw [← rp3Chart_image]
    exact ⟨0, mem_ball_self one_pos, rfl⟩
  have h2 : rp3Chart.chart 0 ∈ rp3Set := by
    rw [h]
    exact mem_univ _
  have h3 : rp3Height2 (rp3Chart.chart 0) - 16 / 25 ≤ 0 := h2
  have h4 : 16 / 25 < rp3Height2 (rp3Chart.chart 0) := hmem
  linarith

theorem rp3_frontier_nonempty : (frontier rp3Set).Nonempty :=
  nonempty_frontier_iff.2 ⟨(isConnected_rp3Set).nonempty, rp3Set_ne_univ⟩

def rp3Core : SelectedSmoothCore.{0, 0} rp3Set :=
  .puncturedRP3 rp3Solid rp3Chart Subtype.val rp3Solid.embedding rp3Core_range

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

end
