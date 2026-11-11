module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

theorem centered_radial_normalization {X : Type*} [PseudoMetricSpace X] {p : X} {η : X → ℝ}
    {ε : ℝ} (hlip : ∀ x y, |(η x - dist x p) - (η y - dist y p)| ≤ ε * dist x y)
    (q : X) {lam : ℝ} (hlam : 0 < lam) :
    lam * (η q - η q) = 0 ∧ lam * dist p q - lam * dist p q = 0 ∧
      (∀ x y, |(lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
          (lam * (η y - η q) - (lam * dist p y - lam * dist p q))| ≤ ε * (lam * dist x y)) ∧
      (∀ x, |lam * (η x - η q) - (lam * dist p x - lam * dist p q)| ≤ ε * (lam * dist q x)) ∧
      ∀ x y, |lam * (η x - η q) - lam * (η y - η q)| ≤ (1 + ε) * (lam * dist x y) := by
  have hdiff (x y : X) : (lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
      (lam * (η y - η q) - (lam * dist p y - lam * dist p q)) =
      lam * ((η x - dist x p) - (η y - dist y p)) := by
    rw [dist_comm p x, dist_comm p y]
    ring
  have hmain (x y : X) : |(lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
      (lam * (η y - η q) - (lam * dist p y - lam * dist p q))| ≤ ε * (lam * dist x y) := by
    rw [hdiff, abs_mul, abs_of_pos hlam]
    have := hlip x y
    nlinarith
  refine ⟨by ring, by ring, hmain, fun x => ?_, fun x y => ?_⟩
  · have h := hmain x q
    simp only [sub_self, mul_zero, sub_zero] at h
    rwa [dist_comm x q] at h
  · have h := hmain x y
    have hu : |(lam * dist p x - lam * dist p q) - (lam * dist p y - lam * dist p q)| ≤
        lam * dist x y := by
      have e : (lam * dist p x - lam * dist p q) - (lam * dist p y - lam * dist p q) =
          lam * (dist p x - dist p y) := by ring
      rw [e, abs_mul, abs_of_pos hlam]
      have hd : |dist p x - dist p y| ≤ dist x y := by
        rw [dist_comm p x, dist_comm p y]
        exact abs_dist_sub_le x y p
      exact mul_le_mul_of_nonneg_left hd hlam.le
    have e2 : lam * (η x - η q) - lam * (η y - η q) =
        ((lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
          (lam * (η y - η q) - (lam * dist p y - lam * dist p q))) +
        ((lam * dist p x - lam * dist p q) - (lam * dist p y - lam * dist p q)) := by ring
    rw [e2]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε * (lam * dist x y) + lam * dist x y := add_le_add h hu
      _ = (1 + ε) * (lam * dist x y) := by ring

end DifferentialGeometry.Geometry.Collapse
