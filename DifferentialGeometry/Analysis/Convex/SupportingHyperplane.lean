module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

theorem ConvexOn.eqOn_convexHull_of_le_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} {ℓ : E →ᵃ[ℝ] ℝ} {s : Set E} (hg : ConvexOn ℝ Set.univ g)
    (hle : ∀ x, ℓ x ≤ g x) (heq : ∀ x ∈ s, g x = ℓ x) :
    ∀ x ∈ convexHull ℝ s, g x = ℓ x := by
  have hmap (z : E) : ℓ z = ℓ.linear z + ℓ 0 := by
    simpa [vadd_eq_add] using ℓ.map_vadd 0 z
  have haff (a b : ℝ) (hab : a + b = 1) (x y : E) :
      ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
    rw [hmap (a • x + b • y), hmap x, hmap y]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [mul_add, mul_add]
    have h : a * ℓ 0 + b * ℓ 0 = ℓ 0 := by
      rw [← add_mul, hab, one_mul]
    linarith
  have hconv : Convex ℝ {x | g x ≤ ℓ x} := by
    intro x hx y hy a b ha hb hab
    rw [mem_ofPred_eq] at hx hy ⊢
    calc
      g (a • x + b • y) ≤ a * g x + b * g y := by
        simpa only [smul_eq_mul] using hg.2 (mem_univ x) (mem_univ y) ha hb hab
      _ ≤ a * ℓ x + b * ℓ y := by
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = ℓ (a • x + b • y) := (haff a b hab x y).symm
  intro x hx
  exact le_antisymm
    (convexHull_min (fun v hv => by rw [mem_ofPred_eq]; exact (heq v hv).le) hconv hx)
    (hle x)

namespace DifferentialGeometry.Analysis.Convex

theorem convexHull_filter_eq_zero_of_linear_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {s : Finset E} (hnonneg : ∀ v ∈ s, 0 ≤ ℓ v) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) (h0 : ℓ p = 0) :
    p ∈ convexHull ℝ ((s.filter fun v => ℓ v = 0 : Finset E) : Set E) := by
  obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.mp hp
  have hsum : ∑ v ∈ s, w v * ℓ v = 0 := by
    have h := congrArg ℓ hwp
    rw [map_sum, h0] at h
    simpa only [map_smul, smul_eq_mul] using h
  have hzero : ∀ v ∈ s, w v * ℓ v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hw0 v hv) (hnonneg v hv)).mp hsum
  have hw : ∀ v ∈ s, w v ≠ 0 → ℓ v = 0 := fun v hv hne =>
    (mul_eq_zero.mp (hzero v hv)).resolve_left hne
  refine Finset.mem_convexHull'.mpr ⟨w, ?_, ?_, ?_⟩
  · intro v hv
    exact hw0 v (Finset.mem_filter.mp hv).1
  · rw [Finset.sum_filter_of_ne fun v hv hne => hw v hv hne, hw1]
  · rw [Finset.sum_filter_of_ne fun v hv hne => hw v hv (fun h => hne (by rw [h, zero_smul])), hwp]

theorem linear_nonneg_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {s : Finset E} (hnonneg : ∀ v ∈ s, 0 ≤ ℓ v) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) : 0 ≤ ℓ p := by
  obtain ⟨w, hw0, -, hwp⟩ := Finset.mem_convexHull'.mp hp
  rw [← hwp, map_sum]
  exact Finset.sum_nonneg fun v hv => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hw0 v hv) (hnonneg v hv)

end DifferentialGeometry.Analysis.Convex
