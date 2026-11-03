module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ContinuousMultilinearMap

theorem abs_apply_le_sqrt_sum_sq_mul_prod_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {s : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin s => V) ℝ) (v : Fin s → V) :
    |T v| ≤ Real.sqrt (∑ J : Fin s → ι, T (fun k => b (J k)) ^ 2) *
      ∏ i, ‖v i‖ := by
  classical
  have hexp : T v = ∑ J : Fin s → ι,
      (∏ a : Fin s, b.repr (v a) (J a)) * T (fun a : Fin s => b (J a)) := by
    calc
      T v = T (fun a : Fin s => ∑ i : ι, b.repr (v a) i • b i) := by
        congr 1
        funext a
        exact (b.sum_repr (v a)).symm
      _ = ∑ J : Fin s → ι,
            T (fun a : Fin s => b.repr (v a) (J a) • b (J a)) :=
        T.map_sum (fun a i => b.repr (v a) i • b i)
      _ = ∑ J : Fin s → ι,
            (∏ a : Fin s, b.repr (v a) (J a)) * T (fun a : Fin s => b (J a)) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [T.map_smul_univ, smul_eq_mul]
  rw [hexp]
  have hCS : (∑ J : Fin s → ι,
        (∏ a : Fin s, b.repr (v a) (J a)) * T (fun a : Fin s => b (J a))) ^ 2 ≤
      (∑ J : Fin s → ι, (∏ a : Fin s, b.repr (v a) (J a)) ^ 2) *
        (∑ J : Fin s → ι, T (fun a : Fin s => b (J a)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have habs : |∑ J : Fin s → ι,
        (∏ a : Fin s, b.repr (v a) (J a)) * T (fun a : Fin s => b (J a))| ≤
      Real.sqrt (∑ J : Fin s → ι, (∏ a : Fin s, b.repr (v a) (J a)) ^ 2) *
        Real.sqrt (∑ J : Fin s → ι, T (fun a : Fin s => b (J a)) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hCS
  refine habs.trans ?_
  have hfac : (∑ J : Fin s → ι,
        (∏ a : Fin s, b.repr (v a) (J a)) ^ 2) =
      ∏ a : Fin s, ∑ i : ι, b.repr (v a) i ^ 2 := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← Finset.prod_pow]
  have hpar : ∀ a : Fin s, (∑ i : ι, b.repr (v a) i ^ 2) = ‖v a‖ ^ 2 := by
    intro a
    have h := b.sum_sq_norm_inner_left (v a)
    simpa [b.repr_apply_apply, real_inner_comm, sq_abs] using h
  have hfac' : (∑ J : Fin s → ι,
        (∏ a : Fin s, b.repr (v a) (J a)) ^ 2) = ∏ a : Fin s, ‖v a‖ ^ 2 := by
    rw [hfac]
    exact Finset.prod_congr rfl fun a _ => hpar a
  rw [hfac']
  have hsqrt : Real.sqrt (∏ a : Fin s, ‖v a‖ ^ 2) = ∏ a : Fin s, ‖v a‖ := by
    rw [Real.sqrt_prod Finset.univ (fun a _ => sq_nonneg (‖v a‖))]
    exact Finset.prod_congr rfl fun a _ => Real.sqrt_sq (norm_nonneg _)
  rw [hsqrt]
  exact le_of_eq (mul_comm _ _)

end ContinuousMultilinearMap
