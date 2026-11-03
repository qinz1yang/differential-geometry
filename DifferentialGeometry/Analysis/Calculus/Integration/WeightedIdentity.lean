module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis.Calculus.Integration

theorem integral_weighted_mul_eq_of_hasDerivAt_mul {L H : ℝ → ℝ} {l r a : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hL : ContinuousOn L (Icc l r)) (hH : IntervalIntegrable H volume l r)
    (hderiv : ∀ s ∈ Ioo l r,
      HasDerivAt (fun t => t * L t) (L s - 4 * H s) s) :
    4 * (∫ s in l..r, ((s - a) / s) ^ 2 * H s) =
      (∫ s in l..r, (1 - a ^ 2 / s ^ 2) * L s) -
        (((r - a) ^ 2 / r) * L r - ((l - a) ^ 2 / l) * L l) := by
  have hnonzero : ∀ s ∈ Icc l r, s ≠ 0 := fun s hs => (hl.trans_le hs.1).ne'
  let q : ℝ → ℝ := fun s => ((s - a) / s) ^ 2
  have hq : ContinuousOn q (Icc l r) := by
    exact ((continuousOn_id.sub continuousOn_const).div continuousOn_id hnonzero).pow 2
  have hc : ContinuousOn (fun s : ℝ => 1 - a ^ 2 / s ^ 2) (Icc l r) := by
    exact continuousOn_const.sub
      (continuousOn_const.div (continuousOn_id.pow 2)
        (fun s hs => pow_ne_zero 2 (hnonzero s hs)))
  have hqd (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt q (2 * ((s - a) / s) * (a / s ^ 2)) s := by
    have hs0 : s ≠ 0 := hnonzero s (Ioo_subset_Icc_self hs)
    have hh := (((hasDerivAt_id s).sub_const a).div (hasDerivAt_id s) hs0).pow 2
    change HasDerivAt q _ s at hh
    apply hh.congr_deriv
    simp only [Pi.div_apply, id_eq, mul_one, one_mul]
    ring
  have hLagInt : IntervalIntegrable L volume l r := hL.intervalIntegrable_of_Icc hlr
  have hweightedLag : IntervalIntegrable (fun s => (1 - a ^ 2 / s ^ 2) * L s)
      volume l r :=
    hLagInt.continuousOn_mul (by simpa only [uIcc_of_le hlr] using hc)
  have hweightedHam : IntervalIntegrable (fun s => q s * H s) volume l r :=
    hH.continuousOn_mul (by simpa only [uIcc_of_le hlr] using hq)
  have hFcont : ContinuousOn (fun s : ℝ => q s * (s * L s)) (Icc l r) :=
    hq.mul (continuousOn_id.mul hL)
  have hderivq (s : ℝ) (hs : s ∈ Ioo l r) :
      HasDerivAt (fun t : ℝ => q t * (t * L t))
        ((1 - a ^ 2 / s ^ 2) * L s - 4 * (q s * H s)) s := by
    have hs0 := hnonzero s (Ioo_subset_Icc_self hs)
    have hp := (hqd s hs).mul (hderiv s hs)
    apply hp.congr_deriv
    dsimp only [q]
    field_simp [hs0]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    hFcont hderivq (hweightedLag.sub (hweightedHam.const_mul 4))
  rw [intervalIntegral.integral_sub hweightedLag (hweightedHam.const_mul 4),
    intervalIntegral.integral_const_mul] at hFTC
  have hend (s : ℝ) (hs0 : s ≠ 0) :
      q s * (s * L s) = ((s - a) ^ 2 / s) * L s := by
    dsimp only [q]
    field_simp [hs0]
  rw [hend r (ne_of_gt (hl.trans_le hlr)), hend l hl.ne'] at hFTC
  change 4 * (∫ s in l..r, q s * H s) =
    (∫ s in l..r, (1 - a ^ 2 / s ^ 2) * L s) -
      (((r - a) ^ 2 / r) * L r - ((l - a) ^ 2 / l) * L l)
  linarith


theorem integral_sub_four_mul_eq_boundary_of_hasDerivAt_mul {L H : ℝ → ℝ} {a b : ℝ}
    (hu : ContinuousOn (fun s => s * L s) (uIcc a b))
    (hL : IntervalIntegrable L volume a b)
    (hH : IntervalIntegrable H volume a b)
    (hderiv : ∀ s ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun t => t * L t) (L s - 4 * H s) s) :
    ∫ s in a..b, (L s - 4 * H s) = b * L b - a * L a := by
  have hv : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (uIcc a b) := continuousOn_const
  have hv' : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b :=
    intervalIntegrable_const
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun s => s * L s) (v := fun _ : ℝ => (1 : ℝ))
    (u' := fun s => L s - 4 * H s) (v' := fun _ : ℝ => (0 : ℝ))
    hu hv hderiv (by intro s hs; exact hasDerivAt_const s 1)
    (hL.sub (hH.const_mul 4)) hv'
  simp only [mul_zero, mul_one] at hparts
  rw [intervalIntegral.integral_zero] at hparts
  linarith only [hparts]

end DifferentialGeometry.Analysis.Calculus.Integration
