module

public import DifferentialGeometry.Geometry.Metric.Approximation.SmallFactorExclusion

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe w

theorem not_small_factor_of_edge_numbers {X : Type*} [MetricSpace X] {p : X} {β Δ κ : ℝ}
    (hΔ : 1 ≤ Δ) (hκ : κ ≤ 1) (x : Fin 3 → X) (hx : ∀ i, x i ∈ Metric.ball p β⁻¹)
    (hd : ∀ i j, i ≠ j → |dist (x i) (x j) - 4 * (1000 * Δ + 1)| ≤ κ) :
    ¬ ∃ (Z : Type w) (mZ : MetricSpace Z) (z : Z), letI := mZ
      Bornology.IsBounded (Set.univ : Set Z) ∧ Metric.diam (Set.univ : Set Z) < 1000 * Δ ∧
      Nonempty (KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), z)) β) := by
  rintro ⟨Z, mZ, z, hb, hdiam, hf⟩
  have hβ1 := hf.some.error_lt_one
  exact not_small_factor_of_three_points x hx hd (by linarith) ⟨Z, mZ, z, hb, hdiam, hf⟩

end DifferentialGeometry.MetricGeometry
