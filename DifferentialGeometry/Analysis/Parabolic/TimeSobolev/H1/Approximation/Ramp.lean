module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace timeH1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem rampDown_smooth (T : ℝ) (z : X) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ ((T - t) / T) • z) (Icc (0 : ℝ) T) :=
  (((contDiff_const.sub contDiff_id).div_const T).smul_const z).contDiffOn

noncomputable def rampUp (T : ℝ) (z : X) : timeH1 X T :=
  if hT : 0 ≤ T then
    ofContDiffOn hT (fun t : ℝ ↦ (t / T) • z) (show ContDiffOn ℝ 1 (fun t : ℝ => (t / T) • z) (Icc (0 : ℝ) T) from ((contDiff_id.div_const T).smul_const z).contDiffOn)
  else
    0

noncomputable def rampDown (T : ℝ) (z : X) : timeH1 X T :=
  if hT : 0 ≤ T then
    ofContDiffOn hT (fun t : ℝ ↦ ((T - t) / T) • z) (rampDown_smooth T z)
  else
    0

theorem rampUp_apply {T t : ℝ} (hT : 0 ≤ T) (z : X)
    (ht : t ∈ Icc (0 : ℝ) T) :
    (rampUp T z).toFun t = (t / T) • z := by
  rw [rampUp, dite_eq_left hT]
  exact toFun_ofContDiffOn hT _ (show ContDiffOn ℝ 1 (fun t : ℝ => (t / T) • z) (Icc (0 : ℝ) T) from ((contDiff_id.div_const T).smul_const z).contDiffOn) ht

theorem rampDown_apply {T t : ℝ} (hT : 0 ≤ T) (z : X)
    (ht : t ∈ Icc (0 : ℝ) T) :
    (rampDown T z).toFun t = ((T - t) / T) • z := by
  rw [rampDown, dite_eq_left hT]
  exact toFun_ofContDiffOn hT _ (rampDown_smooth T z) ht

theorem rampUp_zero {T : ℝ} (hT : 0 < T) (z : X) :
    (rampUp T z).toFun 0 = 0 := by
  rw [rampUp_apply hT.le z ⟨le_rfl, hT.le⟩, zero_div, zero_smul]

theorem rampUp_end {T : ℝ} (hT : 0 < T) (z : X) :
    (rampUp T z).toFun T = z := by
  rw [rampUp_apply hT.le z ⟨hT.le, le_rfl⟩, div_self hT.ne', one_smul]

theorem rampDown_zero {T : ℝ} (hT : 0 < T) (z : X) :
    (rampDown T z).toFun 0 = z := by
  rw [rampDown_apply hT.le z ⟨le_rfl, hT.le⟩, sub_zero,
    div_self hT.ne', one_smul]

theorem rampDown_end {T : ℝ} (hT : 0 < T) (z : X) :
    (rampDown T z).toFun T = 0 := by
  rw [rampDown_apply hT.le z ⟨hT.le, le_rfl⟩, sub_self, zero_div, zero_smul]

omit [CompleteSpace X] in
theorem rampUp_deriv {T : ℝ} (hT : 0 < T) (z : X) :
    (rampUp T z).deriv =ᵐ[timeMeasure T] fun _ ↦ (1 / T) • z := by
  rw [rampUp, dite_eq_left hT.le]
  filter_upwards [deriv_ofContDiffOn hT.le _ (show ContDiffOn ℝ 1 (fun t : ℝ => (t / T) • z) (Icc (0 : ℝ) T) from ((contDiff_id.div_const T).smul_const z).contDiffOn)] with t ht
  rw [ht]
  exact (((hasDerivAt_id t).div_const T).smul_const z).deriv

omit [CompleteSpace X] in
theorem rampDown_deriv {T : ℝ} (hT : 0 < T) (z : X) :
    (rampDown T z).deriv =ᵐ[timeMeasure T] fun _ ↦ (-(1 / T)) • z := by
  rw [rampDown, dite_eq_left hT.le]
  filter_upwards [deriv_ofContDiffOn hT.le _ (rampDown_smooth T z)] with t ht
  rw [ht]
  simpa only [Pi.sub_apply, id_eq, zero_sub, neg_div, one_div] using
    ((((hasDerivAt_const t T).sub (hasDerivAt_id t)).div_const T).smul_const z).deriv

theorem rampUp_smul {T : ℝ} (hT : 0 < T) (c : ℝ) (z : X) :
    rampUp T (c • z) = c • rampUp T z := by
  apply timeH1.ext
  · rw [← toFun_zero (rampUp T (c • z)), initial_smul,
      ← toFun_zero (rampUp T z), rampUp_zero hT, rampUp_zero hT, smul_zero]
  · rw [timeH1.deriv_smul]
    apply Lp.ext
    filter_upwards [rampUp_deriv hT (c • z), rampUp_deriv hT z,
      Lp.coeFn_smul c (rampUp T z).deriv] with t hcz hz hc
    rw [hcz, hc, Pi.smul_apply, hz]
    simp only [smul_smul, mul_comm]

theorem rampDown_smul {T : ℝ} (hT : 0 < T) (c : ℝ) (z : X) :
    rampDown T (c • z) = c • rampDown T z := by
  apply timeH1.ext
  · rw [← toFun_zero (rampDown T (c • z)), initial_smul,
      ← toFun_zero (rampDown T z), rampDown_zero hT, rampDown_zero hT]
  · rw [timeH1.deriv_smul]
    apply Lp.ext
    filter_upwards [rampDown_deriv hT (c • z), rampDown_deriv hT z,
      Lp.coeFn_smul c (rampDown T z).deriv] with t hcz hz hc
    rw [hcz, hc, Pi.smul_apply, hz]
    simp only [smul_smul, mul_comm]


theorem rampUp_add {T : ℝ} (hT : 0 < T) (z w : X) :
    rampUp T (z + w) = rampUp T z + rampUp T w := by
  apply timeH1.ext
  · rw [← toFun_zero (rampUp T (z + w)), initial_add,
      ← toFun_zero (rampUp T z), ← toFun_zero (rampUp T w),
      rampUp_zero hT, rampUp_zero hT, rampUp_zero hT, add_zero]
  · rw [timeH1.deriv_add]
    apply Lp.ext
    filter_upwards [rampUp_deriv hT (z + w), rampUp_deriv hT z,
      rampUp_deriv hT w, Lp.coeFn_add (rampUp T z).deriv
        (rampUp T w).deriv] with t hzw hz hw hadd
    rw [hzw, hadd, Pi.add_apply, hz, hw, smul_add]

theorem rampDown_add {T : ℝ} (hT : 0 < T) (z w : X) :
    rampDown T (z + w) = rampDown T z + rampDown T w := by
  apply timeH1.ext
  · rw [← toFun_zero (rampDown T (z + w)), initial_add,
      ← toFun_zero (rampDown T z), ← toFun_zero (rampDown T w),
      rampDown_zero hT, rampDown_zero hT, rampDown_zero hT]
  · rw [timeH1.deriv_add]
    apply Lp.ext
    filter_upwards [rampDown_deriv hT (z + w), rampDown_deriv hT z,
      rampDown_deriv hT w, Lp.coeFn_add (rampDown T z).deriv
        (rampDown T w).deriv] with t hzw hz hw hadd
    rw [hzw, hadd, Pi.add_apply, hz, hw, smul_add]

noncomputable def rampUpLinearMap (T : ℝ) (hT : 0 < T) : X →ₗ[ℝ] timeH1 X T where
  toFun := rampUp T
  map_add' := rampUp_add hT
  map_smul' := rampUp_smul hT

noncomputable def rampDownLinearMap (T : ℝ) (hT : 0 < T) : X →ₗ[ℝ] timeH1 X T where
  toFun := rampDown T
  map_add' := rampDown_add hT
  map_smul' := rampDown_smul hT

theorem rampUp_tendsto {T : ℝ} (hT : 0 < T) [FiniteDimensional ℝ X]
    {z : ℕ → X} {z₀ : X} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => rampUp T (z n)) atTop (𝓝 (rampUp T z₀)) :=
  (LinearMap.continuous_of_finiteDimensional (rampUpLinearMap T hT)).continuousAt.tendsto.comp hz

theorem rampDown_tendsto {T : ℝ} (hT : 0 < T) [FiniteDimensional ℝ X]
    {z : ℕ → X} {z₀ : X} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => rampDown T (z n)) atTop (𝓝 (rampDown T z₀)) :=
  (LinearMap.continuous_of_finiteDimensional (rampDownLinearMap T hT)).continuousAt.tendsto.comp hz

end timeH1

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
