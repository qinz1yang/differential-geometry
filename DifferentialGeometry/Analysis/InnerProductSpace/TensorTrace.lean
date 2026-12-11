module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

section TensorPowerNormBody

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ContinuousMultilinearMap

theorem abs_apply_le_sqrt_sum_sq_mul_prod_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

end

end TensorPowerNormBody

open scoped InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def metricTraceFirstTwo
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℕ)
    (T : (Fin (s + 2) → V) → ℝ) :
    (Fin s → V) → ℝ :=
  fun v => ∑ i : ι, T (Fin.cons (b i) (Fin.cons (b i) v))

noncomputable def normSq
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℕ)
    (F : (Fin s → V) → ℝ) : ℝ :=
  ∑ J : Fin s → ι, (F (fun j => b (J j))) ^ 2

private theorem cons_apply_cons_apply
    {ι : Type*} [Fintype ι] {s : ℕ} (b : OrthonormalBasis ι ℝ V) (I : Fin s → ι) (i : ι) :
    (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))) : Fin (s + 2) → V) =
      fun j => b ((Fin.cons i (Fin.cons i I) : Fin (s + 2) → ι) j) := by
  funext j
  refine Fin.cases ?_ (fun j1 => ?_) j
  · rfl
  · refine Fin.cases ?_ (fun j2 => ?_) j1 <;> rfl

theorem normSq_metricTraceFirstTwo_le_card
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℕ)
    (T : (Fin (s + 2) → V) → ℝ) :
    normSq b s (metricTraceFirstTwo b s T) ≤
      (Fintype.card (Fin s → ι) : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        normSq b (s + 2) T := by
  classical
  let n : ℝ := Fintype.card ι
  let full : ℝ := ∑ J : Fin (s + 2) → ι,
    (T (fun j => b (J j))) ^ 2
  have hfull_nonneg : 0 ≤ full := by
    apply Finset.sum_nonneg
    intro J _
    positivity
  have hterm : ∀ (I : Fin s → ι) (i : ι),
      (T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 ≤ full := by
    intro I i
    have hmem : Fin.cons i (Fin.cons i I) ∈ (Finset.univ : Finset (Fin (s + 2) → ι)) :=
      Finset.mem_univ _
    have h := Finset.single_le_sum
      (fun J (_ : J ∈ (Finset.univ : Finset (Fin (s + 2) → ι))) =>
        sq_nonneg (T (fun j => b (J j))))
      hmem
    rw [show (T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 =
        (T (fun j => b ((Fin.cons i (Fin.cons i I) : Fin (s + 2) → ι) j))) ^ 2 from by
      rw [cons_apply_cons_apply]]
    exact h
  have hcs : ∀ I : Fin s → ι,
      (∑ i : ι, T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 ≤
        n * ∑ i : ι, (T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 := by
    intro I
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset ι))
      (f := fun i => T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j)))))
    simpa [n, Finset.card_univ] using h
  have hinner : ∀ I : Fin s → ι,
      (∑ i : ι, T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 ≤
        n * (Fintype.card ι : ℝ) * full := by
    intro I
    calc
      (∑ i : ι, T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 ≤
          n * ∑ i : ι, (T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 := hcs I
      _ ≤ n * ∑ _i : ι, full := by
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum
          intro i _
          exact hterm I i
        · positivity
      _ = n * (Fintype.card ι : ℝ) * full := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc
    normSq b s (metricTraceFirstTwo b s T) =
        ∑ I : Fin s → ι,
          (∑ i : ι, T (Fin.cons (b i) (Fin.cons (b i) (fun j => b (I j))))) ^ 2 := by
      rfl
    _ ≤ ∑ _I : Fin s → ι, (n * (Fintype.card ι : ℝ) * full) := by
      apply Finset.sum_le_sum
      intro I _
      exact hinner I
    _ = (Fintype.card (Fin s → ι) : ℝ) * (n * (Fintype.card ι : ℝ) * full) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card (Fin s → ι) : ℝ) * (Fintype.card ι : ℝ) ^ 2 * full := by
      simp only [n]
      ring
    _ = (Fintype.card (Fin s → ι) : ℝ) * (Fintype.card ι : ℝ) ^ 2 *
        normSq b (s + 2) T := by
      rfl

theorem normSq_metricTraceFirstTwo_le
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℕ)
    (T : (Fin (s + 2) → V) → ℝ) :
    normSq b s (metricTraceFirstTwo b s T) ≤
      (Fintype.card ι : ℝ) ^ (s + 2) * normSq b (s + 2) T := by
  have h := normSq_metricTraceFirstTwo_le_card b s T
  by_cases hι : Fintype.card ι = 0
  · simpa [hι] using h
  · have hcard : (Fintype.card (Fin s → ι) : ℝ) * (Fintype.card ι : ℝ) ^ 2 =
        (Fintype.card ι : ℝ) ^ (s + 2) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [← pow_add]
    rwa [hcard] at h

noncomputable def bilinearSharp
    [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V →L[ℝ] ℝ) : V →ₗ[ℝ] V :=
  letI : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  (InnerProductSpace.toDual ℝ V).symm.toLinearMap.comp T.toLinearMap

lemma bilinearSharp_inner
    [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    ⟪bilinearSharp T v, w⟫_ℝ = T v w := by
  simp [bilinearSharp]

theorem trace_comp_eq_sum_of_inner_eq
    (S : V →ₗ[ℝ] V) (T : V → V → ℝ)
    (hS : ∀ v w, ⟪S v, w⟫_ℝ = T v w)
    (hT : ∀ v w, T v w = T w v)
    (D : V →ₗ[ℝ] V) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    LinearMap.trace ℝ V (S.comp D) =
      ∑ i, T (b i) (D (b i)) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, real_inner_comm, hS]
  exact hT (D (b i)) (b i)

theorem trace_metricSharp_comp_eq_inner_symm
    [FiniteDimensional ℝ V]
    (T : V →L[ℝ] V →L[ℝ] ℝ) (hT : ∀ v w, T v w = T w v)
    (D : V →L[ℝ] V) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    LinearMap.trace ℝ V ((bilinearSharp T).comp D.toLinearMap) =
      ∑ i, T (b i) (D (b i)) :=
  trace_comp_eq_sum_of_inner_eq (bilinearSharp T) (fun v w => T v w)
    (fun v w => bilinearSharp_inner T v w) hT D.toLinearMap b

end DifferentialGeometry.Analysis.InnerProductSpace
