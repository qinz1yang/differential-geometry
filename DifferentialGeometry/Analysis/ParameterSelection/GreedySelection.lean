module

public import Mathlib.MeasureTheory.Measure.Basic

public section

section volumeBudgetDonor



set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.ParameterSelection

theorem card_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*}
    (s : Finset ι) (A : ι → Set X) (v V : ℝ≥0∞) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hdisj : (s : Set ι).PairwiseDisjoint A) (hv : ∀ i ∈ s, v ≤ μ (A i))
    (hV : μ Set.univ ≤ V) :
    (s.card : ℝ≥0∞) * v ≤ V := by
  calc (s.card : ℝ≥0∞) * v = ∑ _i ∈ s, v := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, μ (A i) := Finset.sum_le_sum hv
    _ = μ (⋃ i ∈ s, A i) := (measure_biUnion_finset hdisj hA).symm
    _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    _ ≤ V := hV

theorem card_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*}
    (s : Finset ι) (A : ι → Set X) {v V : ℝ} (hv0 : 0 < v) (hV0 : 0 ≤ V)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hv : ∀ i ∈ s, ENNReal.ofReal (v / 2) ≤ μ (A i)) (hV : μ Set.univ ≤ ENNReal.ofReal V) :
    (s.card : ℝ) ≤ 2 * V / v := by
  have h := card_mul_le μ s A (ENNReal.ofReal (v / 2)) (ENNReal.ofReal V) hA hdisj hv hV
  have hcast : (s.card : ℝ≥0∞) = ENNReal.ofReal (s.card : ℝ) := by
    rw [ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff hV0] at h
  rw [le_div_iff₀ hv0]
  nlinarith
end DifferentialGeometry.Analysis.ParameterSelection
end volumeBudgetDonor

set_option autoImplicit false

open MeasureTheory Set Function

universe u

namespace DifferentialGeometry.Analysis.ParameterSelection

end DifferentialGeometry.Analysis.ParameterSelection

namespace DifferentialGeometry.Analysis.ParameterSelection

theorem greedy_select {Y : Type*} (good : ∀ n : ℕ, (Fin n → Y) → Prop)
    (Done : ∀ n : ℕ, (Fin n → Y) → Prop) (N : ℕ)
    (hbound : ∀ n (fam : Fin n → Y), good n fam → n ≤ N) (h0 : good 0 Fin.elim0)
    (hstep : ∀ n (fam : Fin n → Y), good n fam →
      Done n fam ∨ ∃ y : Y, good (n + 1) (Fin.snoc (α := fun _ => Y) fam y)) :
    ∃ n, ∃ fam : Fin n → Y, good n fam ∧ Done n fam := by
  suffices H : ∀ d n (fam : Fin n → Y), N - n ≤ d → good n fam →
      ∃ m, ∃ fam' : Fin m → Y, good m fam' ∧ Done m fam' from
    H N 0 Fin.elim0 (Nat.sub_le _ _) h0
  intro d
  induction d with
  | zero =>
    intro n fam hd hg
    rcases hstep n fam hg with hD | ⟨y, hy⟩
    · exact ⟨n, fam, hg, hD⟩
    · exact absurd (hbound _ _ hy) (by omega)
  | succ d ih =>
    intro n fam hd hg
    rcases hstep n fam hg with hD | ⟨y, hy⟩
    · exact ⟨n, fam, hg, hD⟩
    · exact ih (n + 1) _ (by omega) hy

theorem greedy_select_card_le {Y : Type*} (good : ∀ n : ℕ, (Fin n → Y) → Prop)
    (Done : ∀ n : ℕ, (Fin n → Y) → Prop) {v V : ℝ} (hv0 : 0 < v) (hV0 : 0 ≤ V)
    (hvol : ∀ n (fam : Fin n → Y), good n fam →
      ∃ (X : Type u) (_ : MeasurableSpace X) (μ : Measure X) (A : Fin n → Set X),
        (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧
        (∀ i, ENNReal.ofReal (v / 2) ≤ μ (A i)) ∧ μ univ ≤ ENNReal.ofReal V)
    (h0 : good 0 Fin.elim0)
    (hstep : ∀ n (fam : Fin n → Y), good n fam →
      Done n fam ∨ ∃ y : Y, good (n + 1) (Fin.snoc (α := fun _ => Y) fam y)) :
    ∃ n, ∃ fam : Fin n → Y, good n fam ∧ Done n fam ∧ (n : ℝ) ≤ 2 * V / v := by
  have hcard : ∀ n (fam : Fin n → Y), good n fam → (n : ℝ) ≤ 2 * V / v := by
    intro n fam hg
    obtain ⟨X, _, μ, A, hA, hdisj, hv, hV⟩ := hvol n fam hg
    have h := DifferentialGeometry.Analysis.ParameterSelection.card_le μ (Finset.univ : Finset (Fin n)) A hv0 hV0
      (fun i _ => hA i) (by rw [Finset.coe_univ]; exact Set.pairwise_univ.mpr hdisj)
      (fun i _ => hv i) hV
    simpa using h
  obtain ⟨n, fam, hg, hD⟩ :=
    DifferentialGeometry.Analysis.ParameterSelection.greedy_select good Done ⌊2 * V / v⌋₊
      (fun n fam hg => Nat.le_floor (hcard n fam hg)) h0 hstep
  exact ⟨n, fam, hg, hD, hcard n fam hg⟩

end DifferentialGeometry.Analysis.ParameterSelection
