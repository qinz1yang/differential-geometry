module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

public section

section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.Integration.Measure.Family

theorem antitoneOn_exp_mul_of_deriv_le_on
    {f f' : Real → Real} {K : Real} {J : Set Real}
    (hJ : Convex Real J)
    (hcont : ContinuousOn f J)
    (hderiv : ∀ t ∈ interior J, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ interior J, f' t ≤ K * f t) :
    AntitoneOn (fun t => Real.exp (-K * t) * f t) J := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos hJ
  · exact ContinuousOn.mul
      (Real.continuous_exp.comp_continuousOn
        ((continuous_const.mul continuous_id).continuousOn)) hcont
  · intro t ht
    have hw : HasDerivAt (fun s : Real => Real.exp (-K * s))
        (Real.exp (-K * t) * (-K)) t := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul (-K)).exp
    exact (hw.mul (hderiv t ht)).hasDerivWithinAt
  · intro t ht
    have hw : HasDerivAt (fun s : Real => Real.exp (-K * s))
        (Real.exp (-K * t) * (-K)) t := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id t).const_mul (-K)).exp
    have hinside : -K * f t + f' t ≤ 0 := by
      linarith [hle t ht]
    have hmul := mul_le_mul_of_nonneg_left hinside
      (Real.exp_pos (-K * t)).le
    calc
      Real.exp (-K * t) * (-K) * f t + Real.exp (-K * t) * f' t =
          Real.exp (-K * t) * (-K * f t + f' t) := by ring
      _ ≤ Real.exp (-K * t) * 0 := hmul
      _ = 0 := mul_zero _

theorem antitoneOn_exp_mul_of_deriv_le
    {f f' : Real → Real} {a b K : Real}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ K * f t) :
    AntitoneOn (fun t => Real.exp (-K * t) * f t) (Icc a b) := by
  apply antitoneOn_exp_mul_of_deriv_le_on (J := Icc a b) (convex_Icc a b) hcont
  · intro t ht
    exact hderiv t (by simpa only [interior_Icc] using ht)
  · intro t ht
    exact hle t (by simpa only [interior_Icc] using ht)

end DifferentialGeometry.Analysis.Integration.Measure.Family
end
end

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure.Family

theorem antitoneOn_exp_mul_volume_of_scalar_lower_bound
    {α : Type*} [MeasurableSpace α]
    {mu : Real → Measure α} {V : Real → Real} {s : Real → α → Real}
    {K : Real} {J : Set Real}
    (hJ : Convex Real J)
    (hV : ContinuousOn V J)
    (hmu : ∀ t ∈ interior J, IsFiniteMeasure (mu t))
    (hvol : ∀ t ∈ interior J, ∫ _x, (1 : Real) ∂mu t = V t)
    (hV' : ∀ t ∈ interior J, HasDerivAt V (-∫ x, s t x ∂mu t) t)
    (hs : ∀ t ∈ interior J, ∀ x, -K ≤ s t x)
    (hInt : ∀ t ∈ interior J, Integrable (s t) (mu t)) :
    AntitoneOn (fun t => Real.exp (-K * t) * V t) J := by
  apply DifferentialGeometry.Analysis.Integration.Measure.Family.antitoneOn_exp_mul_of_deriv_le_on
    (J := J) (f := V) (f' := fun t => -∫ x, s t x ∂ mu t) hJ hV
  · exact hV'
  · intro t ht
    let : IsFiniteMeasure (mu t) := hmu t ht
    have hconst : Integrable (fun _ : α => K) (mu t) := integrable_const K
    have hnonneg : 0 ≤ ∫ x, (K + s t x) ∂ mu t :=
      integral_nonneg (fun x =>
        neg_le_iff_add_nonneg'.mp (hs t ht x))
    have htotal : (mu t univ).toReal = V t := by
      simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def] using
        hvol t ht
    have hsum : K * V t + ∫ x, s t x ∂ mu t =
        ∫ x, (K + s t x) ∂ mu t := by
      rw [integral_add hconst (hInt t ht), integral_const]
      simp only [smul_eq_mul, Measure.real_def, htotal]
      ring
    nlinarith

theorem antitoneOn_rpow_mul_volume_of_scalar_lower_bound
    {α : Type*} [MeasurableSpace α]
    {mu : Real → Measure α} {V : Real → Real} {s : Real → α → Real}
    {a c : Real} {J : Set Real}
    (hJ : Convex Real J)
    (hV : ContinuousOn V J)
    (hpos : ∀ t ∈ J, 0 < t + c)
    (hmu : ∀ t ∈ interior J, IsFiniteMeasure (mu t))
    (hvol : ∀ t ∈ interior J, ∫ _x, (1 : Real) ∂mu t = V t)
    (hV' : ∀ t ∈ interior J, HasDerivAt V (-∫ x, s t x ∂mu t) t)
    (hs : ∀ t ∈ interior J, ∀ x, -a / (t + c) ≤ s t x)
    (hInt : ∀ t ∈ interior J, Integrable (s t) (mu t)) :
    AntitoneOn (fun t => (t + c) ^ (-a) * V t) J := by
  let F : Real → Real := fun t => (t + c) ^ (-a) * V t
  have hweight : ContinuousOn (fun t : Real => (t + c) ^ (-a)) J :=
    (continuous_id.add continuous_const).continuousOn.rpow_const
      (fun t ht => Or.inl (hpos t ht).ne')
  have hFcont : ContinuousOn F J := hweight.mul hV
  refine antitoneOn_of_hasDerivWithinAt_nonpos hJ hFcont
    (f' := fun t => (-a) * (t + c) ^ (-a - 1) * V t +
      (t + c) ^ (-a) * (-∫ x, s t x ∂ mu t)) ?_ ?_
  · intro t ht
    have htJ : t ∈ J := interior_subset ht
    have hpow : HasDerivAt (fun s : Real => (s + c) ^ (-a))
        ((-a) * (t + c) ^ (-a - 1)) t := by
      simpa only [one_mul] using
        ((hasDerivAt_id' t).add_const c).rpow_const (p := -a)
          (Or.inl (hpos t htJ).ne')
    exact (hpow.mul (hV' t ht)).hasDerivWithinAt
  · intro t ht
    have htJ : t ∈ J := interior_subset ht
    have hpos' : 0 < t + c := hpos t htJ
    let : IsFiniteMeasure (mu t) := hmu t ht
    have hconst : Integrable (fun _ : α => -a / (t + c)) (mu t) :=
      integrable_const _
    have hnonpos :
        ∫ x, (-a / (t + c) - s t x) ∂ mu t ≤ 0 :=
      integral_nonpos (fun x => sub_nonpos.mpr (hs t ht x))
    have htotal : (mu t univ).toReal = V t := by
      simpa only [integral_const, smul_eq_mul, mul_one, Measure.real_def] using
        hvol t ht
    have hderiv :
        (-a) * (t + c) ^ (-a - 1) * V t +
            (t + c) ^ (-a) * (-∫ x, s t x ∂ mu t) =
          (t + c) ^ (-a) *
            ∫ x, (-a / (t + c) - s t x) ∂ mu t := by
      rw [integral_sub hconst (hInt t ht), integral_const]
      simp only [smul_eq_mul, Measure.real_def, htotal,
        Real.rpow_sub_one hpos'.ne']
      ring
    rw [hderiv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (le_of_lt (Real.rpow_pos_of_pos hpos' _)) hnonpos

end DifferentialGeometry.Analysis.Integration.Measure.Family
