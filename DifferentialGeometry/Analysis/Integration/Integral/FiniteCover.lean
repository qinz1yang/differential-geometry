module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

@[expose] public section

namespace DifferentialGeometry.Analysis

open MeasureTheory

theorem intervalIntegrable_iff_forall_finiteCover
    {ι : Type*} [Finite ι] {a b : ℝ}
    (l r : ι → ℝ) (f : ℝ → ℝ) (g : ι → ℝ → ℝ)
    (hab : a ≤ b) (hlr : ∀ j, l j ≤ r j)
    (hsub : ∀ j, Set.Icc (l j) (r j) ⊆ Set.Icc a b)
    (hcover : Set.Icc a b ⊆ ⋃ j, Set.Icc (l j) (r j))
    (hae : ∀ j, f =ᵐ[volume.restrict (Set.Ioo (l j) (r j))] g j) :
    IntervalIntegrable f volume a b ↔ ∀ j, IntervalIntegrable (g j) volume (l j) (r j) := by
  constructor
  · intro hf j
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (hlr j)]
    have hfIcc : IntegrableOn f (Set.Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hf
    have hfIoo : IntegrableOn f (Set.Ioo (l j) (r j)) volume :=
      hfIcc.mono_set (Set.Ioo_subset_Icc_self.trans (hsub j))
    exact hfIoo.congr_fun_ae (hae j)
  · intro hg
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hfIcc (j : ι) : IntegrableOn f (Set.Icc (l j) (r j)) volume := by
      have hgIcc : IntegrableOn (g j) (Set.Icc (l j) (r j)) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (hlr j)).1 (hg j)
      have hgIoo : IntegrableOn (g j) (Set.Ioo (l j) (r j)) volume :=
        hgIcc.mono_set Set.Ioo_subset_Icc_self
      have hfIoo : IntegrableOn f (Set.Ioo (l j) (r j)) volume :=
        hgIoo.congr_fun_ae (hae j).symm
      exact (integrableOn_Icc_iff_integrableOn_Ioo (f := f)).2 hfIoo
    have hUnion : IntegrableOn f (⋃ j, Set.Icc (l j) (r j)) volume :=
      integrableOn_finite_iUnion.2 hfIcc
    exact hUnion.mono_set hcover

end DifferentialGeometry.Analysis
