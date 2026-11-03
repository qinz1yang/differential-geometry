module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

theorem dist_le_mul_dist_of_dist_le_two_pow_mul {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → X} {H : ℝ} (hH : 0 < H)
    (hf : ∀ x y z : X, dist y x ≤ dist z x →
      dist (f y) (f x) ≤ H * dist (f z) (f x))
    (k : ℕ) (x y z : X) (hyz : dist y x ≤ 2 ^ k * dist z x) :
    dist (f y) (f x) ≤ ((H + 1) ^ k * H) * dist (f z) (f x) := by
  induction k generalizing x y z with
  | zero => simpa using hf x y z (by simpa using hyz)
  | succ k ih =>
    let p := midpoint ℝ x y
    have hp : dist p x = dist y x / 2 := by
      simp [p, dist_comm, div_eq_mul_inv, mul_comm]
    have hmid : dist (f y) (f p) ≤ H * dist (f x) (f p) :=
      hf p y x (by simp [p, dist_left_midpoint, dist_right_midpoint])
    have hhalf : dist p x ≤ (2 : ℝ) ^ k * dist z x := by
      rw [hp]
      rw [pow_succ] at hyz
      linarith
    calc
      _ ≤ dist (f y) (f p) + dist (f p) (f x) := dist_triangle _ _ _
      _ ≤ (H + 1) * dist (f p) (f x) := by rw [dist_comm (f x) (f p)] at hmid; linarith
      _ ≤ (H + 1) * (((H + 1) ^ k * H) * dist (f z) (f x)) :=
        mul_le_mul_of_nonneg_left (ih x p z hhalf) (by positivity)
      _ = _ := by rw [pow_succ]; ring
