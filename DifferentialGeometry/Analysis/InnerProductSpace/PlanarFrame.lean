module

public import DifferentialGeometry.Analysis.InnerProductSpace.QuadraticBounds
public import DifferentialGeometry.Analysis.Normed.Euclidean

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem gram_quad_of_singular {V : Type*} (S : Set V) (A : V → ℝ²) {γ β : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 10) (hβ : 0 ≤ β) (hβγ : β ≤ γ / 2)
    (hup : ∀ w ∈ S, ‖A w‖ ≤ 1 + γ)
    (hlow : ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ w ∈ S, 1 - (γ + β) < inner ℝ (A w) ξ) :
    ∀ ξ : ℝ², ‖ξ‖ = 1 → (∀ w ∈ S, inner ℝ (A w) ξ ^ 2 ≤ 1 + 3 * γ) ∧
      ∃ w ∈ S, 0 < inner ℝ (A w) ξ ∧ 1 - 3 * γ ≤ inner ℝ (A w) ξ ^ 2 :=
  inner_sq_bounds_of_norm_le_and_dual_lower_bound S A hγ hγ1 hβ hβγ hup hlow

theorem norm_le_abs_add_abs (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v 0| + |v 1| := by
  simpa only [Fin.sum_univ_two] using
    DifferentialGeometry.Analysis.EuclideanSpace.norm_le_sum_abs (n := 2) v

end DifferentialGeometry.Analysis
