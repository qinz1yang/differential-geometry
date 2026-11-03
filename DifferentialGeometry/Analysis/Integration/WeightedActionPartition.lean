module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Integration

open Set MeasureTheory
open scoped BigOperators Interval Function

theorem weightedIntegral_eq_sum_of_partition {ι : Type*} [Fintype ι]
    (w : ℝ → ℝ) (L : ℝ → ℝ) (Lj : ι → ℝ → ℝ) (l r : ι → ℝ) {a b : ℝ}
    (hab : a ≤ b) (hlr : ∀ j, l j ≤ r j)
    (hsub : ∀ j, Icc (l j) (r j) ⊆ Icc a b)
    (hcover : Icc a b ⊆ ⋃ j, Icc (l j) (r j))
    (hdisj : Pairwise (Disjoint on fun j => Ioo (l j) (r j)))
    (heq : ∀ j, EqOn L (Lj j) (Ioo (l j) (r j)))
    (hL : ∀ j, IntervalIntegrable (fun t => w t * Lj j t) volume (l j) (r j)) :
    (∫ t in a..b, w t * L t) = ∑ j, ∫ t in l j..r j, w t * Lj j t := by
  classical
  let f : ℝ → ℝ := fun t => w t * L t
  let fj : ι → ℝ → ℝ := fun j t => w t * Lj j t
  let s : ι → Set ℝ := fun j => Ioo (l j) (r j)
  have hsubset : (⋃ j, s j) ⊆ Ioo a b := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨j, hxj⟩
    exact ⟨(hsub j ⟨le_rfl, hlr j⟩).1.trans_lt hxj.1,
      hxj.2.trans_le (hsub j ⟨hlr j, le_rfl⟩).2⟩
  have hdiff : Ioo a b \ (⋃ j, s j) ⊆ ⋃ j, ({l j} ∪ {r j} : Set ℝ) := by
    intro x hx
    have hxab : x ∈ Icc a b := ⟨hx.1.1.le, hx.1.2.le⟩
    rcases mem_iUnion.mp (hcover hxab) with ⟨j, hj⟩
    have hxnot : x ∉ s j := fun hxj => hx.2 (mem_iUnion.mpr ⟨j, hxj⟩)
    simp only [s, mem_Ioo, not_and_or, not_lt] at hxnot
    rcases hxnot with hxl | hxr
    · have hxeq : x = l j := le_antisymm hxl hj.1
      exact mem_iUnion.mpr ⟨j, by simp [hxeq]⟩
    · have hxeq : x = r j := le_antisymm hj.2 hxr
      exact mem_iUnion.mpr ⟨j, by simp [hxeq]⟩
  have hfin : (⋃ j, ({l j} ∪ {r j} : Set ℝ)).Finite :=
    Set.finite_iUnion fun j => (Set.finite_singleton (l j)).union
      (Set.finite_singleton (r j))
  have hnull : volume (Ioo a b \ (⋃ j, s j)) = 0 :=
    measure_mono_null hdiff (hfin.measure_zero volume)
  have hset : Ioo a b =ᵐ[volume] ⋃ j, s j := by
    rw [ae_eq_set]
    exact ⟨hnull, by rw [sdiff_eq_empty.mpr hsubset, measure_empty]⟩
  have hint (j : ι) : IntegrableOn f (s j) volume := by
    have hbase : IntegrableOn (fj j) (s j) volume := by
      have hioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hlr j)).mp (hL j)
      exact hioc.mono_set Ioo_subset_Ioc_self
    have hcongr : f =ᵐ[volume.restrict (s j)] fj j := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp only [f, fj]
      rw [heq j hx]
    exact hbase.congr_fun_ae hcongr.symm
  have hpiece (j : ι) : (∫ x in s j, f x) = ∫ x in l j..r j, fj j x := by
    change (∫ x in Ioo (l j) (r j), f x) = ∫ x in l j..r j, fj j x
    rw [intervalIntegral.integral_of_le (hlr j), integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards with x hx
    simp only [f, fj]
    rw [heq j hx]
  have hunion : (∫ x in ⋃ j, s j, f x) = ∑ j, ∫ x in s j, f x :=
    integral_iUnion_fintype (fun j => measurableSet_Ioo) hdisj hint
  have hleft : (∫ x in a..b, f x) = ∫ x in ⋃ j, s j, f x := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_set hset
  change (∫ x in a..b, f x) = ∑ j, ∫ x in l j..r j, fj j x
  rw [hleft, hunion]
  exact Finset.sum_congr rfl fun j _ => hpiece j


theorem weightedIntegral_eq_of_eqOn (w : ℝ → ℝ) {L L' : ℝ → ℝ} {a b : ℝ}
    (heq : EqOn L L' (uIoo a b)) :
    (∫ t in a..b, w t * L t) = ∫ t in a..b, w t * L' t := by
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  change w t * L t = w t * L' t
  rw [heq ht]


theorem weightedIntegral_eq_of_ae_eq (w : ℝ → ℝ) {L L' : ℝ → ℝ} {a b : ℝ}
    (h : (fun t => w t * L t) =ᵐ[volume.restrict (Ι a b)] (fun t => w t * L' t)) :
    (∫ t in a..b, w t * L t) = ∫ t in a..b, w t * L' t :=
  intervalIntegral.integral_congr_ae_restrict h

end DifferentialGeometry.Analysis.Integration
