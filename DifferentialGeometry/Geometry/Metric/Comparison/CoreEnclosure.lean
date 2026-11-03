module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Function

namespace DifferentialGeometry.Geometry

theorem sublevel_subset_interior_image_of_distortion {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] (j : X → Y) (hj : IsOpenMap j) {q n : X} {R : ℝ}
    (hnR : dist q n + 3 ≤ R)
    (hdist : ∀ x ∈ ball q R, ∀ y ∈ ball q R, |dist (j x) (j y) - dist x y| < 1 / 10)
    (hcov : ball (j q) (dist q n + 1) ⊆ j '' ball q R) {η : Y → ℝ} {e : ℝ}
    (he : e < 1 / 40) (hclose : ∀ x, |η x - dist (j n) x| < e) {D : Set X}
    (hin : closedBall n (1 / 2) ⊆ interior D) (hout : D ⊆ ball n 2) :
    {x | η x ≤ 1 / 8} ⊆ interior (j '' D) ∧ j '' D ⊆ {x | η x < 3} := by
  have hqn : 0 ≤ dist q n := dist_nonneg
  have hqR : q ∈ ball q R := mem_ball_self (by linarith only [hqn, hnR])
  have hnR' : n ∈ ball q R := by rw [mem_ball, dist_comm]; linarith only [hnR]
  have hDR : D ⊆ ball q R := fun x hx => by
    have h := hout hx
    rw [mem_ball] at h ⊢
    have htri := dist_triangle x n q
    rw [dist_comm n q] at htri
    linarith only [h, htri, hnR]
  refine ⟨fun y hy => ?_, ?_⟩
  · have hy' : η y ≤ 1 / 8 := hy
    have hyn : dist (j n) y < 3 / 20 := by
      have hlt := (abs_lt.mp (hclose y)).1
      linarith only [hlt, hy', he]
    have hjqn := (abs_lt.mp (hdist q hqR n hnR')).2
    have hyq : y ∈ ball (j q) (dist q n + 1) := by
      rw [mem_ball]
      have htri := dist_triangle y (j n) (j q)
      rw [dist_comm y (j n), dist_comm (j n) (j q)] at htri
      linarith only [htri, hyn, hjqn]
    obtain ⟨x, hxR, rfl⟩ := hcov hyq
    have hnx := (abs_lt.mp (hdist n hnR' x hxR)).1
    have hxn : x ∈ closedBall n (1 / 2) := by
      rw [mem_closedBall, dist_comm]
      linarith only [hnx, hyn]
    have hopen : IsOpen (j '' interior D) := hj _ isOpen_interior
    exact interior_maximal (image_mono interior_subset) hopen ⟨x, hin hxn, rfl⟩
  · rintro y ⟨x, hx, rfl⟩
    have hxn : dist n x < 2 := by rw [dist_comm]; exact hout hx
    have h1 := (abs_lt.mp (hdist n hnR' x (hDR hx))).2
    have h2 := (abs_lt.mp (hclose (j x))).2
    change η (j x) < 3
    linarith only [h1, h2, hxn, he]

end DifferentialGeometry.Geometry
