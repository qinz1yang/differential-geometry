module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Topology.Order.MonotoneEndpoint

@[expose] public section

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

private theorem primitive_cont {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => ∫ r in a..t, f r) (Icc a b) := by
  intro t ht
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hi : IntervalIntegrable f volume a t :=
    (hf.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable
  have hm : StronglyMeasurableAtFilter f (𝓝[Icc a b] t) volume :=
    ⟨Icc a b, self_mem_nhdsWithin, hf.aestronglyMeasurable measurableSet_Icc⟩
  exact (intervalIntegral.integral_hasDerivWithinAt_right hi hm (hf t ht)).continuousWithinAt

private theorem weighted_comparison_le_of_antitone {rho w : ℝ → ℝ} {a b k : ℝ}
    (hab : a < b) (hrho : ContinuousOn rho (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (hint : AntitoneOn
      (fun t => Real.exp (∫ r in a..t, rho r) * w t +
        k * ∫ v in a..t, Real.exp (∫ r in a..v, rho r)) (Ioo a b)) :
    Real.exp (∫ r in a..b, rho r) * w b ≤
      w a - k * ∫ v in a..b, Real.exp (∫ r in a..v, rho r) := by
  have hi : ContinuousOn (fun t => Real.exp (∫ r in a..t, rho r)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (primitive_cont hrho)
  have hc := (hi.mul hw).add ((primitive_cont hi).const_mul k)
  have he := DifferentialGeometry.Topology.antitoneOn_Ioo_le_right hab hc hint
  change Real.exp (∫ r in a..b, rho r) * w b +
      k * (∫ v in a..b, Real.exp (∫ r in a..v, rho r)) ≤
    Real.exp (∫ r in a..a, rho r) * w a +
      k * (∫ v in a..a, Real.exp (∫ r in a..v, rho r)) at he
  simp only [intervalIntegral.integral_same, Real.exp_zero, one_mul, mul_zero, add_zero] at he
  linarith

theorem exp_integral_mul_le_of_forall_subinterval {rho w : ℝ → ℝ} {a b k : ℝ}
    (hab : a < b) (hrho : ContinuousOn rho (Icc a b))
    (hw : ContinuousOn w (Icc a b))
    (hint : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo s b,
      Real.exp (∫ r in s..t, rho r) * w t ≤
        w s - k * ∫ v in s..t, Real.exp (∫ r in s..v, rho r)) :
    Real.exp (∫ r in a..b, rho r) * w b ≤
      w a - k * ∫ v in a..b, Real.exp (∫ r in a..v, rho r) := by
  let F : ℝ → ℝ → ℝ := fun s t => Real.exp (∫ r in s..t, rho r)
  have hInt {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      IntervalIntegrable rho volume s t :=
    (hrho.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hFcont : ContinuousOn (F a) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn (primitive_cont hrho)
  have hFInt {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      IntervalIntegrable (F a) volume s t :=
    (hFcont.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  apply weighted_comparison_le_of_antitone hab hrho hw
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact le_rfl
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have ht' : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hcoc (r : ℝ) (hr : r ∈ Icc s t) : F a r = F a s * F s r := by
    have hr' : r ∈ Icc a b := ⟨hs.1.le.trans hr.1, hr.2.trans ht.2.le⟩
    dsimp only [F]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hInt ha hs') (hInt hs' hr'), Real.exp_add]
  have hJ : (∫ r in a..t, F a r) = (∫ r in a..s, F a r) +
      F a s * ∫ r in s..t, F s r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hFInt ha hs') (hFInt hs' ht')]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hst.le] at hr
    exact hcoc r hr
  have h := hint s hs t ⟨hst, ht.2⟩
  change F s t * w t ≤ w s - k * ∫ r in s..t, F s r at h
  have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (∫ r in a..s, rho r)).le
  change F a t * w t + k * (∫ r in a..t, F a r) ≤
    F a s * w s + k * (∫ r in a..s, F a r)
  rw [hcoc t ⟨hst.le, le_rfl⟩, hJ]
  change F a s * (F s t * w t) ≤
    F a s * (w s - k * ∫ r in s..t, F s r) at hm
  nlinarith [hm]

end DifferentialGeometry.Analysis
