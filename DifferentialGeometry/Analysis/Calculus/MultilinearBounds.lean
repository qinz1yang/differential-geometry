module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ContinuousMultilinearMap

theorem norm_apply_sub_le
    {ι : Type*} [Fintype ι] [LinearOrder ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ContinuousMultilinearMap ℝ E G) (x y : ∀ i, E i) :
    ‖f x - f y‖ ≤ ∑ i, ‖f‖ *
      (∏ j ∈ Finset.univ.filter (fun j => j < i), ‖y j‖) *
      ‖x i - y i‖ *
      (∏ j ∈ Finset.univ.filter (fun j => i < j), ‖x j‖) := by
  classical
  let w : ι → (i : ι) → E i := fun i j =>
    if j < i then y j else if i = j then y j - x j else x j
  let z : ι → (i : ι) → E i := fun i j =>
    if j < i then y j else if i = j then x j - y j else x j
  have htel : f x - f y = ∑ i, f (z i) := by
    have h := f.toMultilinearMap.map_sub_map_piecewise y x Finset.univ
    have hw : (∑ i, f (w i)) = f y - f x := by
      simpa [w] using h.symm
    have hneg : f x - f y = -(∑ i, f (w i)) := by
      rw [hw]
      abel
    have hz (i : ι) : f (z i) = -f (w i) := by
      have hzupdate : z i = Function.update (w i) i (x i - y i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [z, lt_irrefl, ite_false, ite_true, Function.update_self]
        · have hij : i ≠ j := fun h => hji h.symm
          by_cases hlt : j < i
          · simp only [z, w, hij, hlt, ite_true, Function.update_of_ne hji]
          · simp only [z, w, hij, hlt, ite_false, Function.update_of_ne hji]
      have hwupdate : Function.update (w i) i (y i - x i) = w i := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [w, lt_irrefl, ite_false, ite_true, Function.update_self]
        · have hij : i ≠ j := fun h => hji h.symm
          simp only [w, hij, Function.update_of_ne hji]
      rw [hzupdate, show x i - y i = -(y i - x i) by abel]
      change f.toMultilinearMap (Function.update (w i) i (-(y i - x i))) =
        -f.toMultilinearMap (w i)
      rw [f.toMultilinearMap.map_update_neg, hwupdate]
    calc
      f x - f y = -(∑ i, f (w i)) := hneg
      _ = ∑ i, -f (w i) :=
        (Finset.sum_neg_distrib (s := Finset.univ) (f := fun i => f (w i))).symm
      _ = ∑ i, f (z i) := Finset.sum_congr rfl fun i _ => (hz i).symm
  have hprod (i : ι) :
      (∏ j, ‖z i j‖) =
        (∏ j ∈ Finset.univ.filter (fun j => j < i), ‖y j‖) *
        ‖x i - y i‖ *
        (∏ j ∈ Finset.univ.filter (fun j => i < j), ‖x j‖) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ) (fun j => j < i)]
    have hnot : (Finset.univ.filter (fun j => ¬ j < i)) =
        insert i (Finset.univ.filter (fun j => i < j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases lt_trichotomy j i with hlt | heq | hgt
        · exact (h hlt).elim
        · exact Or.inl heq
        · exact Or.inr hgt
      · rintro (heq | hgt)
        · rw [heq]
          exact lt_irrefl i
        · exact not_lt.mpr hgt.le
    rw [hnot, Finset.prod_insert]
    · have hbefore :
          (∏ j ∈ Finset.univ.filter (fun j => j < i), ‖z i j‖) =
            ∏ j ∈ Finset.univ.filter (fun j => j < i), ‖y j‖ := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        simp only [z, (Finset.mem_filter.mp hj).2, ite_true]
      have hafter :
          (∏ j ∈ Finset.univ.filter (fun j => i < j), ‖z i j‖) =
            ∏ j ∈ Finset.univ.filter (fun j => i < j), ‖x j‖ := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hlt : ¬j < i := not_lt.mpr (Finset.mem_filter.mp hj).2.le
        have hne : i ≠ j := (Finset.mem_filter.mp hj).2.ne
        simp only [z, hlt, hne, ite_false]
      rw [hbefore, hafter]
      simp only [z, lt_irrefl, ite_false, ite_true]
      ring
    · simp
  calc
    ‖f x - f y‖ = ‖∑ i, f (z i)‖ := by rw [htel]
    _ ≤ ∑ i, ‖f (z i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖f‖ *
        (∏ j ∈ Finset.univ.filter (fun j => j < i), ‖y j‖) *
        ‖x i - y i‖ *
        (∏ j ∈ Finset.univ.filter (fun j => i < j), ‖x j‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc
        ‖f (z i)‖ ≤ ‖f‖ * ∏ j, ‖z i j‖ := f.le_opNorm (z i)
        _ = ‖f‖ *
            (∏ j ∈ Finset.univ.filter (fun j => j < i), ‖y j‖) *
            ‖x i - y i‖ *
            (∏ j ∈ Finset.univ.filter (fun j => i < j), ‖x j‖) := by
          rw [hprod i]
          ring

end ContinuousMultilinearMap
