module

public import Mathlib.Analysis.Convex.Measure

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory MeasureTheory.Measure

theorem iUnion_interior_ae_eq_iUnion_of_convex {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [IsAddHaarMeasure μ] {q : ι → Set E}
    (hq : ∀ i, Convex ℝ (q i)) :
    (⋃ i, interior (q i)) =ᵐ[μ] ⋃ i, q i := by
  rw [ae_eq_set]
  constructor
  · have hsub : (⋃ i, interior (q i)) \ (⋃ i, q i) = ∅ := by
      simp only [sdiff_eq_empty, iUnion_subset_iff]
      exact fun i => interior_subset.trans (subset_iUnion q i)
    rw [hsub, measure_empty]
  · refine measure_mono_null ?_
      (measure_iUnion_null_iff.mpr fun i => Convex.addHaar_frontier μ (hq i))
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    exact mem_iUnion.mpr ⟨i, ⟨subset_closure hi,
      fun hin => hx.2 (mem_iUnion.mpr ⟨i, hin⟩)⟩⟩
