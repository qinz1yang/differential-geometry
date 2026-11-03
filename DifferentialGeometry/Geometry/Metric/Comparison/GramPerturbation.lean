module

public import DifferentialGeometry.Analysis.LinearAlgebra.NeumannBound
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

namespace DifferentialGeometry

open scoped BigOperators

open DifferentialGeometry.Analysis

theorem abs_inner_le_two_mul_sum_of_gram_close {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g h : InnerProductSpace.Core ℝ V} {e : Module.Basis ι ℝ V}
    (hON : ∀ i j, g.inner (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hclose : ∑ i, ∑ j, |g.inner (e i) (e j) - h.inner (e i) (e j)| ≤ (1 / 2 : ℝ))
    (X : V) (k : ι) :
    |g.inner X (e k)| ≤ 2 * ∑ l, |h.inner X (e l)| := by
  classical
  let gLin : ι → V →ₗ[ℝ] ℝ := fun l =>
    { toFun := fun X => g.inner X (e l)
      map_add' := fun X Y => g.add_left X Y (e l)
      map_smul' := fun c X => by
        rw [g.smul_left]
        simp }
  let hLin : ι → V →ₗ[ℝ] ℝ := fun l =>
    { toFun := fun X => h.inner X (e l)
      map_add' := fun X Y => h.add_left X Y (e l)
      map_smul' := fun c X => by
        rw [h.smul_left]
        simp }
  have hg_expand : ∀ l, g.inner X (e l) =
      ∑ m, e.repr X m * g.inner (e m) (e l) := by
    intro l
    calc g.inner X (e l) = gLin l X := rfl
      _ = gLin l (∑ m, e.repr X m • e m) := by rw [e.sum_repr X]
      _ = ∑ m, e.repr X m • gLin l (e m) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m _ => by rw [map_smul]
      _ = ∑ m, e.repr X m * g.inner (e m) (e l) := rfl
  have hh_expand : ∀ l, h.inner X (e l) =
      ∑ m, e.repr X m * h.inner (e m) (e l) := by
    intro l
    calc h.inner X (e l) = hLin l X := rfl
      _ = hLin l (∑ m, e.repr X m • e m) := by rw [e.sum_repr X]
      _ = ∑ m, e.repr X m • hLin l (e m) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun m _ => by rw [map_smul]
      _ = ∑ m, e.repr X m * h.inner (e m) (e l) := rfl
  have hrepr : ∀ l, e.repr X l = g.inner X (e l) := by
    intro l
    rw [hg_expand l]
    simp [hON]
  have hsplit : ∀ l, g.inner X (e l) =
      h.inner X (e l) +
        ∑ m, g.inner X (e m) *
          (g.inner (e m) (e l) - h.inner (e m) (e l)) := by
    intro l
    rw [hg_expand l, hh_expand l, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hrepr m]
    ring
  exact abs_le_two_mul_sum_of_row_sum_le_half
    (α := fun l => g.inner X (e l)) (β := fun l => h.inner X (e l))
    (D := fun m l => g.inner (e m) (e l) - h.inner (e m) (e l)) hsplit hclose k

end DifferentialGeometry
