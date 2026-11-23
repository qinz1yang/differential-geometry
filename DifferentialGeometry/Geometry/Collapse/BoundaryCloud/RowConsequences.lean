module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockModel
public import DifferentialGeometry.Analysis.Calculus.Cutoff.BoundaryBlockProfile
public import DifferentialGeometry.Analysis.InnerProductSpace.AffineMarkerSpectralSection
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.CollarSupportGeometry
public import DifferentialGeometry.Topology.CompactIntervalPartition
public import DifferentialGeometry.Topology.MetricSpace.LipschitzBallSeparation
public import DifferentialGeometry.Topology.Order.FiniteIntervalCover
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

open DifferentialGeometry.Analysis

section

variable {X : Type*} [PseudoMetricSpace X]

theorem dist_lt_of_mem_reference_ball {p x y : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L)
    (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r) (hr : r * (1000 * L) < 1)
    (hx : dist x p < C * R) (hy : dist y p < C * R) : dist x y < 1 / 250 := by
  have htri := dist_triangle_right x y p
  have h1 : C * R ≤ 95 / 100 * L * R := mul_le_mul_of_nonneg_right hC hR0
  have h2 : L * R < L * (2 * r) := mul_lt_mul_of_pos_left hR hL
  nlinarith

theorem two_thirds_mul_infDist_lt (A : Set X) {p q : X} {Δ R ρq : ℝ} (hΔ : 0 ≤ Δ)
    (hqp : dist q p < 5 * Δ * R) (hR : R < 2 * ρq) (hbuf : 10 * Δ * ρq < infDist q A / 3) :
    2 / 3 * infDist q A < infDist p A := by
  have htri := infDist_le_infDist_add_dist (x := q) (y := p) (s := A)
  have h1 : 5 * Δ * R ≤ 5 * Δ * (2 * ρq) := mul_le_mul_of_nonneg_left hR.le (by positivity)
  linarith

theorem twenty_lt_infDist (A : Set X) {p q : X} {Δ R ρq : ℝ} (hΔ : 0 ≤ Δ)
    (hqp : dist q p < 5 * Δ * R) (hR : R < 2 * ρq) (hbuf : 10 * Δ * ρq < infDist q A / 3)
    (hq : 35 ≤ infDist q A) : 20 < infDist p A := by
  have := two_thirds_mul_infDist_lt A hΔ hqp hR hbuf
  linarith

theorem reference_radius_ge_of_scale_chain {ρp σx σu ρq R : ℝ}
    (hx : 3 / 5 * ρp ≤ σx) (hu : 3 / 5 * σx ≤ σu) (hq : 3 / 5 * σu ≤ ρq) (hR : 4 / 5 * ρq ≤ R) :
    108 / 625 * ρp ≤ R := by
  linarith

theorem two_mul_lt_reference_radius {ρp R r : ℝ} (hR : 108 / 625 * ρp ≤ R) (hρ : 20 * r < ρp)
    (hr : 0 ≤ r) : 2 * r < R := by
  linarith

variable {K : Type*} [NormedAddCommGroup K]

theorem norm_sub_lt_of_isolation {a A : K} {ρp r c₃ : ℝ} (hc₃ : 0 < c₃) (hr : 0 < r)
    (hzero : 20 * r < ρp → a = 0 ∧ A = 0) (herr : ‖a - A‖ < c₃ * ρp) :
    ‖a - A‖ < 20 * c₃ * r := by
  by_cases hρ : 20 * r < ρp
  · obtain ⟨ha, hA⟩ := hzero hρ
    rw [ha, hA, sub_self, norm_zero]
    positivity
  · have h := mul_le_mul_of_nonneg_left (le_of_not_gt hρ) hc₃.le
    linarith

end

theorem dist_center_lt_of_support_meet {d ry rx b σ ρp : ℝ} (hb : 0 ≤ b) (hrx : 0 ≤ rx)
    (hd : d < 80 * b * ry + 8 * b * rx) (hry : ry ≤ 5 * rx / 3) (hrxσ : rx ≤ 5 / 3 * (σ * ρp))
    (hbσ : b * σ ≤ 1 / 10000) (hρ : 0 ≤ ρp) :
    d < 250 * (b * σ) * ρp ∧ d < ρp / 40 := by
  have h1 : 80 * b * ry ≤ 80 * b * (5 * rx / 3) := mul_le_mul_of_nonneg_left hry (by positivity)
  have h2 : b * rx ≤ b * (5 / 3 * (σ * ρp)) := mul_le_mul_of_nonneg_left hrxσ hb
  have hbr : 0 ≤ b * rx := mul_nonneg hb hrx
  have hσρ : b * (σ * ρp) = (b * σ) * ρp := by ring
  have h3 : (b * σ) * ρp ≤ 1 / 10000 * ρp := mul_le_mul_of_nonneg_right hbσ hρ
  have hfirst : d < 250 * (b * σ) * ρp := by nlinarith
  refine ⟨hfirst, ?_⟩
  nlinarith

theorem abs_sub_lt_of_marker_division {η t ζ r : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 78) (hζ1 : ζ ≤ 1)
    (hζ : 1 - r < ζ) (hu : |η * ζ - t| < r) (hr : r < 1) :
    |η - t| < 79 * r / (1 - r) := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hu.le
  have hζpos : 0 < ζ := by linarith
  have hkey : (η - t) * ζ = (η * ζ - t) + t * (1 - ζ) := by ring
  have hprod : |η - t| * ζ < 79 * r := by
    have habs : |(η - t) * ζ| ≤ |η * ζ - t| + t * (1 - ζ) := by
      rw [hkey]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg ht0 (by linarith))]
    rw [abs_mul, abs_of_pos hζpos] at habs
    have : t * (1 - ζ) ≤ 78 * r := by
      have h1 : t * (1 - ζ) ≤ t * r := mul_le_mul_of_nonneg_left (by linarith) ht0
      have h2 : t * r ≤ 78 * r := mul_le_mul_of_nonneg_right ht hr0
      linarith
    linarith
  rw [lt_div_iff₀ (by linarith)]
  have hlow : |η - t| * (1 - r) ≤ |η - t| * ζ :=
    mul_le_mul_of_nonneg_left hζ.le (abs_nonneg _)
  linarith

theorem abs_sub_lt_hundredth_of_marker_division {η t ζ r : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 78)
    (hζ1 : ζ ≤ 1) (hζ : 1 - r < ζ) (hu : |η * ζ - t| < r) (hr : r < 1 / 10000) :
    |η - t| < 1 / 100 := by
  have h := abs_sub_lt_of_marker_division ht0 ht hζ1 hζ hu (by linarith)
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hu.le
  have hden : 0 < 1 - r := by linarith
  have : 79 * r / (1 - r) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    linarith
  linarith

theorem abs_sub_lt_and_boundaryProfile_eq_one_of_block_near {s t r : ℝ}
    (ht : t ∈ Icc (32 : ℝ) 78) (hnear : ‖boundaryBlock s - boundaryBlock t‖ < r)
    (hr : r < 1 / 10000) :
    |s - t| < 1 / 100 ∧ boundaryProfile s = 1 := by
  have hpt : boundaryProfile t = 1 := boundaryProfile_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfst : |(boundaryBlock s - boundaryBlock t).1| < r :=
    (norm_fst_le (boundaryBlock s - boundaryBlock t)).trans_lt hnear
  have hsnd : |(boundaryBlock s - boundaryBlock t).2| < r :=
    (norm_snd_le (boundaryBlock s - boundaryBlock t)).trans_lt hnear
  simp only [Prod.fst_sub, Prod.snd_sub, boundaryBlock_fst, boundaryBlock_snd, hpt,
    mul_one] at hfst hsnd
  have hζ1 := (boundaryProfile_mem_Icc s).2
  have hζ : 1 - r < boundaryProfile s := by linarith [(abs_lt.mp hsnd).1]
  have hclose := abs_sub_lt_hundredth_of_marker_division (by linarith [ht.1]) ht.2 hζ1 hζ hfst hr
  refine ⟨hclose, boundaryProfile_eq_one ⟨?_, ?_⟩⟩
  · linarith [(abs_lt.mp hclose).1, ht.1]
  · linarith [(abs_lt.mp hclose).2, ht.2]

theorem subsingleton_supports_meeting_reference_ball {X ι : Type*} [PseudoMetricSpace X]
    (S : ι → Set X) (hsep : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, 1 ≤ dist x y)
    {p : X} {C R L r : ℝ} (hC : C ≤ 95 / 100 * L) (hL : 0 < L) (hR0 : 0 ≤ R) (hR : R < 2 * r)
    (hr : r * (1000 * L) < 1) :
    {i | (S i ∩ ball p (C * R)).Nonempty}.Subsingleton := by
  intro i hi j hj
  refine Topology.eq_of_supports_meet_small_set S (ball p (C * R)) hsep (fun x hx y hy => ?_) hi hj
  have := dist_lt_of_mem_reference_ball hC hL hR0 hR hr hx hy
  linarith

theorem abs_height_sub_forty_lt_thousandth {u v η ζ ε : ℝ} (hu : |u - η * ζ| < ε)
    (hv : |v - ζ| < ε) (hv9 : 9 / 10 ≤ v) (hε : ε < 1 / 1000000) (heq : u = 40 * v) :
    |η - 40| < 1 / 1000 :=
  (abs_height_sub_forty_lt_of_frontier hu hv hv9 (by linarith) heq).trans
    (height_frontier_bound hε)

theorem boundary_marker_eq_one_of_near_band_point {s t r : ℝ} (ht : t ∈ Icc (32 : ℝ) 78)
    (hnear : ‖boundaryBlock s - boundaryBlock t‖ < r) (hr : r < 1 / 10000) :
    s ∈ Ioo (31 : ℝ) 79 ∧ boundaryProfile s = 1 := by
  obtain ⟨hclose, hone⟩ := abs_sub_lt_and_boundaryProfile_eq_one_of_block_near ht hnear hr
  exact ⟨⟨by linarith [(abs_lt.mp hclose).1, ht.1], by linarith [(abs_lt.mp hclose).2, ht.2]⟩,
    hone⟩

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
