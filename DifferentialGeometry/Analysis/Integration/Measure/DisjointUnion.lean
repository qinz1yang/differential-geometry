module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set

theorem Finset.sum_setIntegral_le_setIntegral_of_pairwise_aedisjoint
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [Fintype ι]
    {f : α → ℝ} {s : ι → Set α} {B : Set α} (hf : IntegrableOn f B μ)
    (hnonneg : ∀ x, 0 ≤ f x) (hmeas : ∀ i, MeasurableSet (s i))
    (hsub : ∀ i, s i ⊆ B)
    (hdisj : Pairwise (fun i j => AEDisjoint μ (s i) (s j))) :
    ∑ i, ∫ x in s i, f x ∂μ ≤ ∫ x in B, f x ∂μ := by
  classical
  have hUnion : IntegrableOn f (⋃ i, s i) μ :=
    hf.mono_set (iUnion_subset hsub)
  have hsum : ∑ i, ∫ x in s i, f x ∂μ = ∫ x in ⋃ i, s i, f x ∂μ := by
    rw [integral_iUnion_ae (fun i => (hmeas i).nullMeasurableSet) hdisj hUnion,
      tsum_fintype]
  rw [hsum]
  exact setIntegral_mono_set hf (Eventually.of_forall hnonneg)
    (Eventually.of_forall (iUnion_subset hsub))
