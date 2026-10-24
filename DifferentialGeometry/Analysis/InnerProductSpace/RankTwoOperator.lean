import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem rankTwo_opNorm_le_of_components
    {L : V →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : 0 ≤ c)
    (h0 : ∀ v, |L v 0| ≤ c * ‖v‖) (h1 : ∀ v, |L v 1| ≤ c * ‖v‖) :
    ‖L‖ ≤ Real.sqrt 2 * c := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have e0 := h0 v
  have e1 := h1 v
  rw [show Real.sqrt 2 * c * ‖v‖ = Real.sqrt (2 * (c * ‖v‖) ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring]
  apply Real.sqrt_le_sqrt
  have a0 : |(L v).ofLp 0| ^ 2 ≤ (c * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) e0 2
  have a1 : |(L v).ofLp 1| ^ 2 ≤ (c * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) e1 2
  linarith

private theorem rankTwo_adjoint_apply
    (L : V →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (w : Fin 2 → V) (hL : ∀ v i, L v i = inner ℝ (w i) v)
    (y : EuclideanSpace ℝ (Fin 2)) : L.adjoint y = y 0 • w 0 + y 1 • w 1 := by
  apply ext_inner_right ℝ
  intro v
  rw [L.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_two,
    _root_.inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [RCLike.inner_apply, conj_trivial, hL]
  ring

private theorem rankTwo_gram_apply
    (L : V →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (w : Fin 2 → V) (hL : ∀ v i, L v i = inner ℝ (w i) v)
    (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (L.comp L.adjoint - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y i =
      y 0 * (inner ℝ (w i) (w 0) - (if i = 0 then 1 else 0)) +
        y 1 * (inner ℝ (w i) (w 1) - (if i = 1 then 1 else 0)) := by
  have hy : y i = y 0 * (if i = 0 then 1 else 0) + y 1 * (if i = 1 then 1 else 0) := by
    fin_cases i <;> simp
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, PiLp.sub_apply, hL, rankTwo_adjoint_apply L w hL y,
    _root_.inner_add_right, real_inner_smul_right]
  rw [hy]
  ring

theorem rank_two_gram_operator_bound (L : V →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (w : Fin 2 → V) {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ v i, L v i = inner ℝ (w i) v)
    (hgram : ∀ i j, |inner ℝ (w i) (w j) - (if i = j then 1 else 0)| ≤ c) :
    ‖L.comp L.adjoint - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 4 * c := by
  let A := L.comp L.adjoint - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hbound (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |A y i| ≤ 2 * c * ‖y‖ := by
    rw [rankTwo_gram_apply L w hL]
    have h0 : |y 0| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    have h1 : |y 1| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      have t0 := mul_le_mul h0 (hgram i 0) (abs_nonneg _) (norm_nonneg _)
      have t1 := mul_le_mul h1 (hgram i 1) (abs_nonneg _) (norm_nonneg _)
      nlinarith)
  have hn := rankTwo_opNorm_le_of_components
    (L := A) (by positivity : 0 ≤ 2 * c) (fun y => hbound y 0) (fun y => hbound y 1)
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [Real.sqrt_nonneg 2]
  exact hn.trans (by nlinarith)

theorem rank_two_operator_bound_of_gram (L : V →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {c : ℝ} (hc : 0 ≤ c)
    (hgram : ‖L.comp L.adjoint -
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ c) :
    ‖L‖ ≤ Real.sqrt (1 + c) := by
  have hnorm := ContinuousLinearMap.norm_adjoint_comp_self L.adjoint
  rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at hnorm
  have htri := norm_le_norm_sub_add (L.comp L.adjoint)
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
  have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + c)
  nlinarith [Real.sqrt_nonneg (1 + c), norm_nonneg L]

end DifferentialGeometry.Analysis.InnerProductSpace
