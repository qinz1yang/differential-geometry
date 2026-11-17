module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import DifferentialGeometry.Analysis.ODE.AreaUpperBarrier
public import DifferentialGeometry.Analysis.ODE.AreaUpperBarrierOffCountable

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry.Analysis Set

namespace ContinuousMap

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]

theorem fundamentalGroup_map_injective_of_area_obstructions (f : C(S, X))
    (obstructions : ∀ x : S, ¬ Function.Injective (FundamentalGroup.map f x) →
      ∃ (T c b : ℝ) (A : ℝ → ℝ), 0 < T + c ∧ 0 < b ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - b))) :
    ∀ x : S, Function.Injective (FundamentalGroup.map f x) := by
  intro x
  by_contra h
  obtain ⟨T, c, b, A, hT, hb, hc, hn, hs⟩ := obstructions x h
  apply not_nonnegative_of_upper_barriers_div_time A T c (3 / 4) b hT (by norm_num) hb hc hn
  intro t ht
  convert hs t ht using 1
  rw [div_mul_eq_div_div]
  ring

end ContinuousMap

namespace DifferentialGeometry.Topology

theorem injective_of_morrey_obstruction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : C(X, Y)) (x : X)
    (harea : ¬ Function.Injective (FundamentalGroup.map φ x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ), 0 ≤ T ∧ 0 < c ∧
        ContinuousOn A (Ici T) ∧ (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, hasLocalSmoothUpperBarrier A (Ici T) t
          (3 * A t / (4 * (t + c)) - Real.pi))) :
    Function.Injective (FundamentalGroup.map φ x) := by
  by_contra h
  obtain ⟨T, c, A, hT, hc, hcont, hn, hb⟩ := harea h
  exact not_nonnegative_area_upper_barriers_pi_shift A T c (by linarith) hcont hn hb

theorem injective_of_morrey_obstruction_off_countable {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (φ : C(X, Y)) (x : X)
    (harea : ¬ Function.Injective (FundamentalGroup.map φ x) →
      ∃ (T c : ℝ) (A : ℝ → ℝ) (E : Set ℝ), E.Countable ∧ 0 ≤ T ∧ 0 < c ∧
        (∀ t ∈ Ici T, 0 ≤ A t) ∧
        (∀ t ∈ Ici T, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ s ∈ Ici T, t - δ < s → s < t → A t ≤ Real.exp ε * A s) ∧
        (∀ t ∈ Ici T ∩ E, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ s, t < s → s < t + δ → A s ≤ Real.exp ε * A t) ∧
        (∀ t ∈ Ici T \ E, ∃ (U : Set ℝ) (B : ℝ → ℝ) (d : ℝ), IsOpen U ∧ t ∈ U ∧
          HasDerivAt B d t ∧ B t = A t ∧ (∀ s ∈ U ∩ Ici T, A s ≤ B s) ∧
          d < 3 * A t / (4 * (t + c)) - Real.pi)) :
    Function.Injective (FundamentalGroup.map φ x) := by
  by_contra h
  obtain ⟨T, c, A, E, hE, hT, hc, hn, hleft, hright, hbar⟩ := harea h
  exact not_nonnegative_of_C1_majorants_off_countable_pi_shift A T c E hE (by linarith) hn
    hleft hright hbar

end DifferentialGeometry.Topology
