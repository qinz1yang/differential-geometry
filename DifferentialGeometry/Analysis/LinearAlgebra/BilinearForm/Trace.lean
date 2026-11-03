module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

theorem bilin_eq_zero_of_nonpos_of_trace_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hn : ∀ v, B v v ≤ 0)
    (ht : ∑ i, B (b i) (b i) = 0) : B = 0 := by
  classical
  have hd (i : ι) : B (b i) (b i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn (b i))).mp ht i (Finset.mem_univ i)
  have hc (i j : ι) : B (b i) (b j) = 0 := by
    have hp := hn (b i + b j)
    have hm := hn (b i - b j)
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply] at hp hm
    rw [hd i, hd j, hs (b j) (b i)] at hp hm
    linarith
  apply b.ext
  intro i
  apply b.ext
  intro j
  simpa only [LinearMap.zero_apply] using hc i j

end
