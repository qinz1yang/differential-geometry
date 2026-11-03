module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_uniform_bound_of_eventually_bounded {X : ℕ → Type*}
    [∀ i, TopologicalSpace (X i)] {K : (i : ℕ) → ℝ → Set (X i)}
    (hK : ∀ i R, IsCompact (K i R)) {f : (i : ℕ) → X i → ℝ}
    (hf : ∀ i, Continuous (f i)) {A : ℝ → ℝ}
    (hex : ∀ R > 0, ∀ᶠ i in Filter.atTop, ∀ x ∈ K i R, |f i x| ≤ A R) :
    ∃ A' : ℝ → ℝ, (∀ R, 0 < A' R) ∧ (∀ R, A R ≤ A' R) ∧
      ∀ R > 0, ∀ i, ∀ x ∈ K i R, |f i x| ≤ A' R := by
  classical
  have hC : ∀ i R, ∃ C, ∀ x ∈ K i R, |f i x| ≤ C := by
    intro i R
    by_cases hne : (K i R).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := (hK i R).exists_isMaxOn hne (hf i).abs.continuousOn
      exact ⟨|f i x₀|, fun x hx => hmax hx⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hne⟩
  choose C hC using hC
  have hN : ∀ R, ∃ N : ℕ, 0 < R → ∀ i, N ≤ i → ∀ x ∈ K i R,
      |f i x| ≤ A R := by
    intro R
    by_cases hR : 0 < R
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hex R hR)
      exact ⟨N, fun _ i hi => hN i hi⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose N hN using hN
  let S : ℝ → ℝ := fun R => ∑ i ∈ Finset.range (N R), max (C i R) 0
  have hS0 : ∀ R, 0 ≤ S R := fun R =>
    Finset.sum_nonneg fun i _ => le_max_right _ _
  refine ⟨fun R => max (A R) 0 + 1 + S R, fun R => ?_, fun R => ?_, ?_⟩
  · linarith [le_max_right (A R) 0, hS0 R]
  · linarith [le_max_left (A R) 0, hS0 R]
  intro R hR i x hx
  by_cases hi : N R ≤ i
  · linarith [hN R hR i hi x hx, le_max_left (A R) 0, hS0 R]
  · have hiN : i ∈ Finset.range (N R) := Finset.mem_range.2 (not_le.1 hi)
    have h1 : max (C i R) 0 ≤ S R :=
      Finset.single_le_sum (f := fun i => max (C i R) 0)
        (fun _ _ => le_max_right _ _) hiN
    linarith [hC i R x hx, le_max_left (C i R) 0, le_max_right (A R) 0]

end DifferentialGeometry.Topology
