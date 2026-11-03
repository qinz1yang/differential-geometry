module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MeasureTheory

theorem withDensity_exp_le_prod {X : Type*} [MeasurableSpace X] (mu : Measure X)
    [SigmaFinite mu] {S : Set (X × ℝ)} (hS : MeasurableSet S)
    (h0 : ∀ p ∈ S, 0 ≤ p.2) :
    (mu.prod volume).withDensity (fun p => ENNReal.ofReal (Real.exp (-p.2))) S ≤
      (mu.prod volume) S := by
  rw [withDensity_apply _ hS, ← setLIntegral_one]
  refine setLIntegral_mono' hS fun p hp => ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h0 p hp)))

theorem withDensity_exp_ge_const_mul {X : Type*} [MeasurableSpace X] (mu : Measure X)
    [SigmaFinite mu] {S : Set (X × ℝ)} (hS : MeasurableSet S) {h : ℝ}
    (hh : ∀ p ∈ S, p.2 ≤ h) :
    ENNReal.ofReal (Real.exp (-h)) * (mu.prod volume) S ≤
      (mu.prod volume).withDensity (fun p => ENNReal.ofReal (Real.exp (-p.2))) S := by
  rw [withDensity_apply _ hS, ← setLIntegral_const]
  refine setLIntegral_mono' hS fun p hp => ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hh p hp)))

end MeasureTheory
