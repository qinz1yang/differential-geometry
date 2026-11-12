module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Geometry.Metric.Approximation.IsometricKleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

namespace KleinerLottApprox

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {p : X} {q : Y} {δ : ℝ}

theorem kl_witness_error_three_twentieths (f : KleinerLottApprox p q (3 / 20)) {ι : Type*}
    (y : ι → Y) (hy : ∀ i, dist (y i) q < 391 / 60) :
    ∃ x : ι → X, (∀ i, x i ∈ Metric.ball p (20 / 3)) ∧
      (∀ i j, |dist (x i) (x j) - dist (y i) (y j)| < 3 / 4) ∧
      (∀ i, dist (x i) p < dist (y i) q + 9 / 20) := by
  have hinv : (3 / 20 : ℝ)⁻¹ = 20 / 3 := by norm_num
  obtain ⟨x, hx, -, hpair, hrad⟩ := f.witness_error y (fun i => by
    have := hy i
    rw [hinv]
    linarith)
  refine ⟨x, fun i => by simpa only [hinv] using hx i, fun i j => ?_, fun i => ?_⟩
  · have := hpair i j
    linarith
  · have := hrad i
    linarith

end KleinerLottApprox

theorem exists_reals_dist_close_to_one :
    ∃ x₀ x₁ : ℝ, |x₀| < 20 / 3 ∧ |x₁| < 20 / 3 ∧ |dist x₀ x₁ - 1| < 3 / 4 ∧
      |x₀| < 1 + 9 / 20 ∧ |x₁| < 2 + 9 / 20 := by
  let f : KleinerLottApprox (0 : ℝ) (0 : ℝ) (3 / 20) :=
    (IsometryEquiv.refl ℝ).toKleinerLottApprox rfl (by norm_num) (by norm_num)
  obtain ⟨x, hx, hpair, hrad⟩ := f.kl_witness_error_three_twentieths
    (fun i : Fin 2 => ((i : ℕ) + 1 : ℝ)) (fun i => by
      fin_cases i <;> simp [Real.dist_eq] <;> norm_num)
  refine ⟨x 0, x 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Real.dist_eq] using hx 0
  · simpa [Real.dist_eq] using hx 1
  · have := hpair 0 1
    simpa [Real.dist_eq] using this
  · have := hrad 0
    simpa [Real.dist_eq] using this
  · have := hrad 1
    simp [Real.dist_eq] at this
    linarith

end DifferentialGeometry.MetricGeometry
