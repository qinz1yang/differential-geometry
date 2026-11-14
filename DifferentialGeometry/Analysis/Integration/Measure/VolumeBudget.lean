module

public import Mathlib.MeasureTheory.Measure.Basic

@[expose] public section



set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration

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
end DifferentialGeometry.Analysis.Integration
