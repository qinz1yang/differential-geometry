module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Group.Continuity

public section

set_option autoImplicit false

noncomputable section

open Set Metric Function
open scoped Topology

namespace DifferentialGeometry.Topology

theorem tsupport_subset_of_continuousOn_norm_lt {X F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] {q : X} {eta : X → F} {zeta : X → ℝ} {R R' r s : ℝ}
    (hη : ContinuousOn eta (ball q R))
    (hball : ∀ x ∈ ball q R, ‖eta x‖ < r → x ∈ ball q R')
    (hζ : ∀ x, zeta x ≠ 0 → x ∈ ball q R ∧ ‖eta x‖ < s)
    (hs : s < r) (hR' : R' < R) :
    tsupport zeta ⊆ {x | x ∈ ball q R ∧ ‖eta x‖ ≤ s} := by
  have hsupp : support zeta ⊆ closedBall q R' := by
    intro x hx
    obtain ⟨hxR, hxs⟩ := hζ x hx
    exact mem_closedBall.mpr (le_of_lt (hball x hxR (hxs.trans hs)))
  intro x hx
  have hxclosed : x ∈ closedBall q R' := closure_minimal hsupp isClosed_closedBall hx
  have hxR : x ∈ ball q R := closedBall_subset_ball hR' hxclosed
  have hcont : ContinuousAt (fun y => ‖eta y‖) x :=
    (hη.continuousAt (isOpen_ball.mem_nhds hxR)).norm
  have hfreq : ∃ᶠ y in 𝓝 x, ‖eta y‖ ≤ s :=
    mem_closure_iff_frequently.mp
      (closure_mono (t := {y | ‖eta y‖ ≤ s}) (fun y hy => (hζ y hy).2.le) hx)
  exact ⟨hxR, le_of_tendsto_of_frequently hcont.tendsto hfreq⟩

theorem tsupport_sub_const_subset_closedBall_of_abs_sub_dist_lt {X : Type*} [MetricSpace X]
    {f eta : X → ℝ} {x₀ : X} {R e t : ℝ} (hR : 0 < R) (hη : Continuous eta)
    (hcl : ∀ x, |eta x - R⁻¹ * dist x x₀| < e)
    (hhigh : ∀ x, t < eta x → f x = t) :
    tsupport (fun x => f x - t) ⊆ closedBall x₀ ((t + e) * R) := by
  refine (closure_minimal (fun x hx => ?_) (isClosed_le hη continuous_const)).trans
    (fun x (hx : eta x ≤ t) => ?_)
  · by_contra hlt
    apply hx
    exact sub_eq_zero.mpr (hhigh x (lt_of_not_ge hlt))
  · rw [mem_closedBall]
    have h1 := (abs_lt.mp (hcl x)).1
    have h3 : R⁻¹ * dist x x₀ < t + e := by linarith only [h1, hx]
    rw [inv_mul_lt_iff₀ hR] at h3
    simpa only [mul_comm] using h3.le

end DifferentialGeometry.Topology
