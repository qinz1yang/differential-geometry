module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set

private theorem eq_const_of_hasDerivAt_zero_on_Iic {f : Real -> Real}
    (hcont : ContinuousOn f (Iic 0))
    (hderiv : forall s, s < 0 -> HasDerivAt f 0 s) {t : Real} (ht : t <= 0) :
    f t = f 0 := by
  have hdiff : DifferentiableOn Real f (interior (Iic 0)) := by
    intro s hs
    exact (hderiv s (by simpa only [interior_Iic, mem_Iio] using hs)).differentiableAt.differentiableWithinAt
  have hzero (s : Real) (hs : s ∈ interior (Iic 0)) : deriv f s = 0 :=
    (hderiv s (by simpa only [interior_Iic, mem_Iio] using hs)).deriv
  have hm := monotoneOn_of_deriv_nonneg (convex_Iic 0) hcont hdiff
    (fun s hs => by rw [hzero s hs])
  have ha := antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont hdiff
    (fun s hs => by rw [hzero s hs])
  exact le_antisymm (hm ht (by simp) ht) (ha ht (by simp) ht)

theorem eq_div_one_sub_mul_of_hasDerivAt_mul_sq {a : Real} {f : Real -> Real}
    (hcont : ContinuousOn f (Iic 0)) (hpos : forall t, t <= 0 -> 0 < f t)
    (hderiv : forall t, t < 0 -> HasDerivAt f (a * f t ^ 2) t) :
    forall t, t <= 0 -> f t = f 0 / (1 - a * f 0 * t) := by
  have hf0 : 0 < f 0 := hpos 0 le_rfl
  intro t ht
  let q : Real -> Real := fun s => (f s)⁻¹ + a * s
  have hqcont : ContinuousOn q (Iic 0) :=
    (hcont.inv₀ (fun s hs => (hpos s hs).ne')).add
      (continuous_const.mul continuous_id).continuousOn
  have hqderiv (s : Real) (hs : s < 0) : HasDerivAt q 0 s := by
    have h := ((hderiv s hs).inv (hpos s hs.le).ne').add
      ((hasDerivAt_id s).const_mul a)
    have hc : -(a * f s ^ 2) / f s ^ 2 + a * 1 = 0 := by
      field_simp [(hpos s hs.le).ne']
      ring
    exact h.congr_deriv hc
  have hq := eq_const_of_hasDerivAt_zero_on_Iic hqcont hqderiv ht
  have htpos := hpos t ht
  dsimp only [q] at hq
  simp only [mul_zero, add_zero, inv_eq_one_div] at hq
  have hinv : 1 / f t = 1 / f 0 - a * t := by linarith
  have hden : 0 < 1 - a * f 0 * t := by
    have hmul : f 0 * (1 / f 0 - a * t) = 1 - a * f 0 * t := by
      field_simp [hf0.ne']
    rw [← hmul]
    exact mul_pos hf0 (by rw [← hinv]; simpa [one_div] using inv_pos.mpr htpos)
  apply (eq_div_iff hden.ne').mpr
  have hm := congrArg (fun r : Real => r * f t) hinv
  field_simp [htpos.ne', hf0.ne'] at hm ⊢
  linarith

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis

open Set

theorem le_of_abs_inv_max_sub_inv_max_le {q Qend Qcap R Rlast L : Real}
    (hq : 0 < q) (hqend : q <= Qend) (hendcap : Qend <= Qcap)
    (hlast : Rlast <= Qend)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| <= L)
    (hbudget : L <= Qend⁻¹ - Qcap⁻¹) : R <= Qcap := by
  have hend : 0 < Qend := hq.trans_le hqend
  have hcap : 0 < Qcap := hend.trans_le hendcap
  have hinv : Qend⁻¹ <= (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqend hlast)
  have hlo : Qcap⁻¹ <= (max q R)⁻¹ := by linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ hcap (hq.trans_le (le_max_left _ _))).mp hlo)

theorem lt_of_abs_inv_max_sub_inv_max_lt {q Qend Qcap R Rlast L : Real}
    (hq : 0 < q) (hqend : q <= Qend) (hendcap : Qend <= Qcap)
    (hlast : Rlast <= Qend)
    (hrec : |(max q R)⁻¹ - (max q Rlast)⁻¹| <= L)
    (hbudget : L < Qend⁻¹ - Qcap⁻¹) : R < Qcap := by
  have hend : 0 < Qend := hq.trans_le hqend
  have hcap : 0 < Qcap := hend.trans_le hendcap
  have hinv : Qend⁻¹ <= (max q Rlast)⁻¹ :=
    inv_anti₀ (hq.trans_le (le_max_left _ _)) (max_le hqend hlast)
  have hlo : Qcap⁻¹ < (max q R)⁻¹ := by linarith [(abs_le.mp hrec).1]
  exact (le_max_right _ _).trans_lt
    ((inv_lt_inv₀ hcap (hq.trans_le (le_max_left _ _))).mp hlo)

end DifferentialGeometry.Analysis
