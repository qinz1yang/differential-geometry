module

public import DifferentialGeometry.Geometry.Curvature.Bounds.Reaction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped BigOperators

variable {Idx : Type*} [Fintype Idx]

theorem compNormSq4_nonneg (R : Idx → Idx → Idx → Idx → Real) :
    0 ≤ compNormSq4 R := by
  unfold compNormSq4
  refine Finset.sum_nonneg fun a _ => ?_
  refine Finset.sum_nonneg fun b _ => ?_
  refine Finset.sum_nonneg fun c _ => ?_
  refine Finset.sum_nonneg fun d _ => ?_
  exact sq_nonneg _

theorem sq_le_compNormSq4
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    (R a b c d) ^ 2 ≤ compNormSq4 R := by
  classical
  unfold compNormSq4
  have hd : (R a b c d) ^ 2 ≤ ∑ d' : Idx, (R a b c d') ^ 2 :=
    Finset.single_le_sum (f := fun d' : Idx => (R a b c d') ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ d)
  have hc : (∑ d' : Idx, (R a b c d') ^ 2) ≤
      ∑ c' : Idx, ∑ d' : Idx, (R a b c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun c' : Idx => ∑ d' : Idx, (R a b c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have hb : (∑ c' : Idx, ∑ d' : Idx, (R a b c' d') ^ 2) ≤
      ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun b' : Idx => ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have ha : (∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2) ≤
      ∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a' b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun a' : Idx => ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a' b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact le_trans hd (le_trans hc (le_trans hb ha))

theorem abs_le_sqrt_compNormSq4
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    |R a b c d| ≤ Real.sqrt (compNormSq4 R) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_compNormSq4 R a b c d)

theorem abs_bTensorDown_le
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    |bTensorDown R a b c d| ≤
      (Fintype.card Idx : Real) ^ 2 * compNormSq4 R := by
  classical
  have hStep :
      |bTensorDown R a b c d| ≤
        ∑ e : Idx, ∑ f : Idx, |R a e b f * R c e d f| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun e _ => ?_
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans hStep ?_
  have hTerm : ∀ e f : Idx,
      |R a e b f * R c e d f| ≤ compNormSq4 R := by
    intro e f
    rw [abs_mul]
    have h1 : |R a e b f| ^ 2 ≤ compNormSq4 R := by
      rw [sq_abs]; exact sq_le_compNormSq4 R a e b f
    have h2 : |R c e d f| ^ 2 ≤ compNormSq4 R := by
      rw [sq_abs]; exact sq_le_compNormSq4 R c e d f
    have hbnd : |R a e b f| ≤ Real.sqrt (compNormSq4 R) :=
      abs_le_sqrt_compNormSq4 R a e b f
    have hbnd2 : |R c e d f| ≤ Real.sqrt (compNormSq4 R) :=
      abs_le_sqrt_compNormSq4 R c e d f
    have hsqrt_nonneg : 0 ≤ Real.sqrt (compNormSq4 R) := Real.sqrt_nonneg _
    calc
      |R a e b f| * |R c e d f|
          ≤ Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq4 R) :=
            mul_le_mul hbnd hbnd2 (abs_nonneg _) hsqrt_nonneg
      _ = compNormSq4 R := Real.mul_self_sqrt (compNormSq4_nonneg R)
  calc
    (∑ e : Idx, ∑ f : Idx, |R a e b f * R c e d f|)
        ≤ ∑ e : Idx, ∑ f : Idx, compNormSq4 R := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact Finset.sum_le_sum fun f _ => hTerm e f
    _ = (Fintype.card Idx : Real) ^ 2 * compNormSq4 R := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
          ring

end DifferentialGeometry.Geometry.Curvature
