module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Analysis.ODE.Comparison.GapComparison

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

def affineComparisonFactor (rho : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (∫ w in s..t, rho w)

def affineComparisonMap (rho : ℝ → ℝ) (s t z : ℝ) : ℝ :=
  (affineComparisonFactor rho s t)⁻¹ *
    (z - 2 * Real.pi * ∫ v in s..t, affineComparisonFactor rho s v)

theorem affineComparisonFactor_continuousOn {rho : ℝ → ℝ} {a b s : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) :
    ContinuousOn (affineComparisonFactor rho s) (Icc a b) := by
  intro t ht
  exact (Analysis.intervalIntegral_hasDerivWithinAt hrho hs ht).exp.continuousWithinAt

theorem affineComparisonFactor_hasDerivWithinAt {rho : ℝ → ℝ} {a b s t : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (affineComparisonFactor rho s)
      (rho t * affineComparisonFactor rho s t) (Icc a b) t := by
  change HasDerivWithinAt (fun v => Real.exp (∫ w in s..v, rho w))
    (rho t * Real.exp (∫ w in s..t, rho w)) (Icc a b) t
  simpa only [mul_comm] using (Analysis.intervalIntegral_hasDerivWithinAt hrho hs ht).exp

theorem affineComparisonFactor_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    affineComparisonFactor rho s t =
      affineComparisonFactor rho s u * affineComparisonFactor rho u t := by
  unfold affineComparisonFactor
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hrho.mono (uIcc_subset_Icc hs hu)).intervalIntegrable
    (hrho.mono (uIcc_subset_Icc hu ht)).intervalIntegrable, Real.exp_add]

theorem affineComparisonPrimitive_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    (∫ v in s..t, affineComparisonFactor rho s v) =
      (∫ v in s..u, affineComparisonFactor rho s v) +
        affineComparisonFactor rho s u * ∫ v in u..t, affineComparisonFactor rho u v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((affineComparisonFactor_continuousOn hrho hs).mono
      (uIcc_subset_Icc hs hu)).intervalIntegrable
    ((affineComparisonFactor_continuousOn hrho hs).mono
      (uIcc_subset_Icc hu ht)).intervalIntegrable]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  exact affineComparisonFactor_cocycle hrho hs hu (uIcc_subset_Icc hu ht hv)

theorem affineComparisonMap_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (hu : u ∈ Icc a b)
    (ht : t ∈ Icc a b) (z : ℝ) :
    affineComparisonMap rho u t (affineComparisonMap rho s u z) =
      affineComparisonMap rho s t z := by
  unfold affineComparisonMap
  rw [affineComparisonFactor_cocycle hrho hs hu ht,
    affineComparisonPrimitive_cocycle hrho hs hu ht]
  field_simp [(show 0 < affineComparisonFactor rho s u from Real.exp_pos _).ne',
    (show 0 < affineComparisonFactor rho u t from Real.exp_pos _).ne']
  ring

theorem affineComparisonMap_hasDerivWithinAt {rho : ℝ → ℝ} {a b s t : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (z : ℝ) :
    HasDerivWithinAt (fun v => affineComparisonMap rho s v z)
      (-2 * Real.pi - rho t * affineComparisonMap rho s t z) (Icc a b) t := by
  have hF := ((affineComparisonFactor_hasDerivWithinAt hrho hs ht).inv
    (show 0 < affineComparisonFactor rho s t from Real.exp_pos _).ne').mul
    ((hasDerivWithinAt_const t (Icc a b) z).sub
      ((Analysis.intervalIntegral_hasDerivWithinAt
        (affineComparisonFactor_continuousOn hrho hs) hs ht).const_mul (2 * Real.pi)))
  convert! hF using 1
  simp only [affineComparisonMap, Pi.inv_apply, Pi.sub_apply]
  field_simp [(show 0 < affineComparisonFactor rho s t from Real.exp_pos _).ne']
  ring

theorem affineComparisonMap_self (rho : ℝ → ℝ) (s z : ℝ) :
    affineComparisonMap rho s s z = z := by
  simp only [affineComparisonMap, affineComparisonFactor, intervalIntegral.integral_same,
    Real.exp_zero, inv_one, one_mul, mul_zero, sub_zero]

theorem affineComparisonMap_sub (rho : ℝ → ℝ) (s t z z' : ℝ) :
    affineComparisonMap rho s t z' - affineComparisonMap rho s t z =
      (affineComparisonFactor rho s t)⁻¹ * (z' - z) := by
  unfold affineComparisonMap
  ring

private theorem intervalIntegral_abs_le_of_abs_le {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) :
    |∫ w in s..t, rho w| ≤ M * (t - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := rho) (C := M) (fun v hv => by
      rw [Real.norm_eq_abs]
      exact hbound v (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hv)))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h

theorem affineComparisonFactor_bounds {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) :
    Real.exp (-M * (t - s)) ≤ affineComparisonFactor rho s t ∧
      affineComparisonFactor rho s t ≤ Real.exp (M * (t - s)) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (intervalIntegral_abs_le_of_abs_le hs ht hst hbound)
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hhi⟩

theorem affineComparisonMap_lipschitz {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hM : 0 ≤ M) (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) (z z' : ℝ) :
    |affineComparisonMap rho s t z' - affineComparisonMap rho s t z| ≤
      Real.exp (M * (b - a)) * |z' - z| := by
  have hsub : affineComparisonMap rho s t z' - affineComparisonMap rho s t z =
      (affineComparisonFactor rho s t)⁻¹ * (z' - z) :=
    affineComparisonMap_sub rho s t z z'
  have hi : (affineComparisonFactor rho s t)⁻¹ ≤ Real.exp (M * (b - a)) := by
    rw [affineComparisonFactor, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hlo := (abs_le.mp (intervalIntegral_abs_le_of_abs_le hs ht hst hbound)).1
    have hlen : M * (t - s) ≤ M * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hM
    linarith
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr (show 0 < affineComparisonFactor rho s t from Real.exp_pos _))]
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

theorem affineComparison_cocycle_and_hasDerivWithinAt {rho : ℝ → ℝ} {a b : ℝ}
    (hrho : ContinuousOn rho (Icc a b)) :
    (∀ s ∈ Icc a b, ∀ u ∈ Icc s b, ∀ t ∈ Icc u b, ∀ z,
      affineComparisonMap rho u t (affineComparisonMap rho s u z) =
        affineComparisonMap rho s t z) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z,
      HasDerivWithinAt (fun v => affineComparisonMap rho s v z)
        (-2 * Real.pi - rho t * affineComparisonMap rho s t z) (Icc a b) t) := by
  refine ⟨?_, ?_⟩
  · intro s hs u hu t ht z
    exact affineComparisonMap_cocycle hrho hs ⟨hs.1.trans hu.1, hu.2⟩
      ⟨hs.1.trans (hu.1.trans ht.1), ht.2⟩ z
  · intro s hs t ht z
    exact affineComparisonMap_hasDerivWithinAt hrho hs ht z

theorem affineComparison_bounds_and_lipschitz {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hM : 0 ≤ M)
    (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) (z z' : ℝ) :
    (Real.exp (-M * (t - s)) ≤ affineComparisonFactor rho s t ∧
      affineComparisonFactor rho s t ≤ Real.exp (M * (t - s))) ∧
    |affineComparisonMap rho s t z' - affineComparisonMap rho s t z| ≤
      Real.exp (M * (b - a)) * |z' - z| := by
  exact ⟨affineComparisonFactor_bounds hs ht hst hbound,
    affineComparisonMap_lipschitz hs ht hst hM hbound z z'⟩

end DifferentialGeometry.Analysis.ODE
