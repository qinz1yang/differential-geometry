module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

open Set
open scoped BigOperators

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def openSimplex (s : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x}

theorem openSimplex_subset_convexHull (s : Finset E) :
    openSimplex s ⊆ convexHull ℝ (s : Set E) := by
  rintro x ⟨w, hw₀, hw₁, hwx⟩
  exact Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw₀ v hv).le, hw₁, hwx⟩

theorem openSimplex_nonempty {s : Finset E} {x : E} (hx : x ∈ openSimplex s) :
    s.Nonempty := by
  obtain ⟨w, hw, hsum, -⟩ := hx
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst s
  simp at hsum

theorem exists_openSimplex_of_mem_convexHull {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : ∃ t ⊆ s, t.Nonempty ∧ x ∈ openSimplex t := by
  classical
  obtain ⟨w, hw₀, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hx
  refine ⟨s.filter fun v => 0 < w v, Finset.filter_subset _ _, ?_, w,
    fun v hv => (Finset.mem_filter.mp hv).2, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have h0 : ∑ v ∈ s, w v = 0 :=
      Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.mp (hne hv)) (hw₀ v hv)
    linarith
  · rw [← hw₁]
    exact Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) (Ne.symm hne)
  · rw [← hwx]
    refine Finset.sum_filter_of_ne fun v hv hne => lt_of_le_of_ne (hw₀ v hv) fun h => hne ?_
    rw [← h, zero_smul]

private theorem eq_on_of_sum_smul_eq {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {w w' : E → ℝ}
    (hw : ∑ v ∈ s, w v = 1) (hw' : ∑ v ∈ s, w' v = 1)
    (h : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) : ∀ v ∈ s, w v = w' v := by
  have hw₁ : ∑ i : s, w i = 1 := by
    rw [Finset.sum_coe_sort s w]
    exact hw
  have hw₂ : ∑ i : s, w' i = 1 := by
    rw [Finset.sum_coe_sort s w']
    exact hw'
  have key := (hs.affineCombination_eq_iff_eq (s := Finset.univ) hw₁ hw₂).mp ?_
  · intro v hv
    exact key ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
    change ∑ i : s, w i • (i : E) = ∑ i : s, w' i • (i : E)
    rw [Finset.sum_coe_sort s (fun v => w v • v), Finset.sum_coe_sort s (fun v => w' v • v)]
    exact h

private theorem eq_openSimplex_of_affineIndependent {s t₁ t₂ : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h₁ : t₁ ⊆ s) (h₂ : t₂ ⊆ s) {x : E}
    (hx₁ : x ∈ openSimplex t₁) (hx₂ : x ∈ openSimplex t₂) : t₁ = t₂ := by
  classical
  obtain ⟨w₁, hw₁pos, hw₁sum, hw₁x⟩ := hx₁
  obtain ⟨w₂, hw₂pos, hw₂sum, hw₂x⟩ := hx₂
  let w₁' : E → ℝ := fun v => if v ∈ t₁ then w₁ v else 0
  let w₂' : E → ℝ := fun v => if v ∈ t₂ then w₂ v else 0
  have hw₁' : ∑ v ∈ s, w₁' v = 1 := by
    simp only [w₁']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₁]
    exact hw₁sum
  have hw₂' : ∑ v ∈ s, w₂' v = 1 := by
    simp only [w₂']
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₂]
    exact hw₂sum
  have hw₁'x : ∑ v ∈ s, w₁' v • v = x := by
    simp only [w₁', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₁]
    exact hw₁x
  have hw₂'x : ∑ v ∈ s, w₂' v • v = x := by
    simp only [w₂', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₂]
    exact hw₂x
  have heq := eq_on_of_sum_smul_eq hs hw₁' hw₂' (hw₁'x.trans hw₂'x.symm)
  apply Finset.Subset.antisymm
  · intro v hv
    have hpos : 0 < w₁ v := hw₁pos v hv
    have h := heq v (h₁ hv)
    rw [show w₁' v = w₁ v by simp [w₁', hv]] at h
    by_contra hmem
    simp [w₂', hmem] at h
    linarith
  · intro v hv
    have hpos : 0 < w₂ v := hw₂pos v hv
    have h := (heq v (h₂ hv)).symm
    rw [show w₂' v = w₂ v by simp [w₂', hv]] at h
    by_contra hmem
    simp [w₁', hmem] at h
    linarith

theorem subset_of_mem_openSimplex_of_mem_convexHull {s t u : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊆ s) (hu : u ⊆ s) {x : E}
    (hx : x ∈ openSimplex t) (hxu : x ∈ convexHull ℝ (u : Set E)) : t ⊆ u := by
  obtain ⟨u', hu'u, -, hxu'⟩ := exists_openSimplex_of_mem_convexHull hxu
  have hu's : u' ⊆ s := hu'u.trans hu
  have hEq : t = u' :=
    eq_openSimplex_of_affineIndependent hs ht hu's hx hxu'
  rw [hEq]
  exact hu'u

theorem existsUnique_openSimplex_of_affineIndependent {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃! t : Finset E, t ⊆ s ∧ t.Nonempty ∧ x ∈ openSimplex t := by
  obtain ⟨t, hts, htne, hxt⟩ := exists_openSimplex_of_mem_convexHull hx
  refine ⟨t, ⟨hts, htne, hxt⟩, ?_⟩
  intro u hu
  exact (eq_openSimplex_of_affineIndependent hs hts hu.1 hxt hu.2.2).symm

end DifferentialGeometry.Analysis.Convex
