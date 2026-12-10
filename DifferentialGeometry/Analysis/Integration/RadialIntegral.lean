module

public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration

section Algebra

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def radialIntegral (k : ℕ) (f : E → F) (x : E) : F :=
  ∫ s in (0 : ℝ)..1, s ^ k • f (s • x)

theorem radialIntegral_comp_linear
    {G : Type*} [AddCommMonoid G] [Module ℝ G]
    (k : ℕ) (f : G → F) (L : E →ₗ[ℝ] G) (x : E) :
    radialIntegral k (fun v => f (L v)) x = radialIntegral k f (L x) := by
  simp only [radialIntegral, map_smul]

variable [CompleteSpace F]

theorem radialIntegral_zero (k : ℕ) (f : E → F) :
    radialIntegral k f 0 = ((k + 1 : ℕ) : ℝ)⁻¹ • f 0 := by
  simp only [radialIntegral, smul_zero]
  rw [intervalIntegral.integral_smul_const, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, one_div, Nat.cast_add, Nat.cast_one]

omit [CompleteSpace F] in
theorem pow_smul_radialIntegral_smul (k : ℕ) (f : E → F) (x : E) (t : ℝ) :
    t ^ (k + 1) • radialIntegral k f (t • x) =
      ∫ s in (0 : ℝ)..t, s ^ k • f (s • x) := by
  have h := intervalIntegral.smul_integral_comp_mul_right
    (a := (0 : ℝ)) (b := 1) (fun s : ℝ => s ^ k • f (s • x)) t
  simp only [zero_mul, one_mul] at h
  rw [← h]
  have heq : (fun s : ℝ => (s * t) ^ k • f ((s * t) • x)) =
      fun s : ℝ => t ^ k • (s ^ k • f (s • (t • x))) := by
    funext s
    rw [mul_pow, smul_smul, smul_smul]
    rw [mul_comm (s ^ k)]
  rw [heq, intervalIntegral.integral_smul]
  rw [smul_smul, pow_succ']
  rfl

end Algebra

section NormedDomain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem hasDerivAt_radialIntegral_smul
    (k : ℕ) {f : E → F} {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hf : ContinuousOn f U) {x : E} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ => radialIntegral k f (t • x))
      (f x - (k + 1 : ℝ) • radialIntegral k f x) 1 := by
  let w := fun s : ℝ => s ^ k • f (s • x)
  let V := (fun s : ℝ => s • x) ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have h1V : (1 : ℝ) ∈ V := by simpa only [V, mem_preimage, one_smul] using hx
  have hw : ContinuousOn w V :=
    (continuousOn_id.pow k).smul
      (hf.comp (by fun_prop) (fun _ hs => hs))
  have hseg : Icc (0 : ℝ) 1 ⊆ V := fun s hs => hstar.smul_mem hx hs.1 hs.2
  have hint : IntervalIntegrable w volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using hw.mono hseg
  have hP := intervalIntegral.integral_hasDerivAt_right hint
    (hw.stronglyMeasurableAtFilter hV 1 h1V) (hw.continuousAt (hV.mem_nhds h1V))
  have hpow : HasDerivAt (fun t : ℝ => (t ^ (k + 1))⁻¹) (-(k + 1 : ℝ)) 1 := by
    have hp := (hasDerivAt_pow (k + 1) (1 : ℝ)).inv (by simp)
    change HasDerivAt (fun t : ℝ => (t ^ (k + 1))⁻¹) _ 1 at hp
    simpa only [one_pow, mul_one, div_one, Nat.cast_add, Nat.cast_one] using hp
  have hd := hpow.smul hP
  have heq : (fun t : ℝ => radialIntegral k f (t • x)) =ᶠ[𝓝 1]
      fun t : ℝ => (t ^ (k + 1))⁻¹ • ∫ s in (0 : ℝ)..t, w s := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with t ht
    rw [← pow_smul_radialIntegral_smul k f x t]
    exact (inv_smul_smul₀ (pow_ne_zero (k + 1) ht) _).symm
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  simp only [w, one_smul, one_pow, inv_one, neg_smul, radialIntegral]
  abel

end NormedDomain

end DifferentialGeometry.Analysis.Integration

namespace MeasureTheory

private theorem integral_norm_rpow_ball_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [instNontrivial : Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α R : ℝ} (hd : 0 < Module.finrank ℝ E) (hα : -(Module.finrank ℝ E : ℝ) < α)
    (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball 0 R) μ ∧
      (∫ x in Metric.ball 0 R, ‖x‖ ^ α ∂μ) =
        (Module.finrank ℝ E : ℝ) * (μ (Metric.ball 0 1)).toReal *
          R ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α) := by
  let d : ℕ := Module.finrank ℝ E
  have hd_one : 1 ≤ d := hd
  have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hα' : -(d : ℝ) < α := hα
  have hα_finite : -1 < (d : ℝ) - 1 + α := by linarith
  have hα_plus : (0 : ℝ) < (d : ℝ) + α := by linarith
  let f : ℝ → ℝ := fun r => if 0 < r ∧ r < R then r ^ α else 0
  have hsupp : ∀ y ∈ Set.Ioi (0 : ℝ), y ^ (d - 1) • f y =
      Set.indicator (Set.Ioo 0 R) (fun y => y ^ ((d : ℝ) - 1 + α)) y := by
    intro y hy
    have hy_pos : 0 < y := hy
    by_cases hlt : y < R
    · have h_in : y ∈ Set.Ioo 0 R := ⟨hy_pos, hlt⟩
      rw [Set.indicator_of_mem h_in]
      have hf_y : f y = y ^ α := by simp [f, hy_pos, hlt]
      rw [show (y ^ (d - 1) • f y) = y ^ (d - 1) * y ^ α by rw [hf_y]; rfl]
      rw [← Real.rpow_natCast y (d - 1), Nat.cast_sub hd_one, ← Real.rpow_add hy_pos]
      push_cast
      ring_nf
    · have h_not_mem : y ∉ Set.Ioo 0 R := fun h => hlt h.2
      rw [Set.indicator_of_notMem h_not_mem]
      have hf_y : f y = 0 := by simp [f, hy_pos, hlt]
      rw [hf_y]
      simp
  have h_int_Ioo : ∫ y in Set.Ioo 0 R, y ^ ((d : ℝ) - 1 + α) ∂volume =
      ∫ y in (0 : ℝ)..R, y ^ ((d : ℝ) - 1 + α) := by
    rw [intervalIntegral.integral_of_le hR.le]
    exact (integral_Ioc_eq_integral_Ioo).symm
  have h_radial : ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • f y =
      R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp]
    rw [setIntegral_indicator measurableSet_Ioo]
    rw [show Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 R = Set.Ioo 0 R from
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self]
    rw [h_int_Ioo, integral_rpow (Or.inl hα_finite)]
    rw [show ((d : ℝ) - 1 + α) + 1 = (d : ℝ) + α by ring]
    rw [show (0 : ℝ) ^ ((d : ℝ) + α) = 0 from Real.zero_rpow hα_plus.ne']
    ring
  have h_radial_integrable : IntegrableOn (fun y : ℝ => y ^ (d - 1) • f y) (Set.Ioi 0) := by
    refine (integrable_indicator_iff measurableSet_Ioo).mpr ?_ |>.integrableOn.congr_fun (fun y hy => (hsupp y hy).symm) measurableSet_Ioi
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr hα_finite
  have h_conv : ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂μ = ∫ x : E, f (‖x‖) ∂μ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    have hmeas0 : μ ({(0 : E)}) = 0 := measure_singleton _
    have hae : ∀ᵐ x ∂μ, x ≠ (0 : E) := compl_mem_ae_iff.mpr hmeas0
    filter_upwards [hae] with x hx
    simp only [f, Set.indicator, Metric.mem_ball, dist_zero_right]
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_cases hlt : ‖x‖ < R
    · rw [ite_eq_left hlt, ite_eq_left (show 0 < ‖x‖ ∧ ‖x‖ < R from ⟨hpos, hlt⟩)]
    · rw [ite_eq_right hlt, ite_eq_right (show ¬ (0 < ‖x‖ ∧ ‖x‖ < R) from fun h => hlt h.2)]
  have hae_ball : (fun x : E => f (‖x‖)) =ᵐ[μ.restrict (Metric.ball 0 R)]
      (fun x : E => ‖x‖ ^ α) := by
    have hzero : ∀ᵐ x ∂(μ.restrict (Metric.ball 0 R)), x ≠ 0 :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : E)))
    filter_upwards [ae_restrict_mem measurableSet_ball, hzero] with x hx hx0
    have hxlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    simp [f, hpos, hxlt]
  constructor
  · exact ((integrableOn_fun_norm_addHaar (μ := μ) (f := f) (r := R)).mpr
      (by simpa only [d] using h_radial_integrable.mono_set Set.Ioo_subset_Ioi_self)).congr_fun_ae hae_ball
  · calc
      ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂μ = ∫ x : E, f (‖x‖) ∂μ := h_conv
      _ = d • (μ : Measure E).real (Metric.ball 0 1) •
          ∫ y in Set.Ioi (0 : ℝ), y ^ (d - 1) • f y :=
        integral_fun_norm_addHaar (μ := μ) f
      _ = (Module.finrank ℝ E : ℝ) * (μ (Metric.ball 0 1)).toReal *
          R ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α) := by
        rw [h_radial]
        simp only [Measure.real, nsmul_eq_mul, smul_eq_mul]
        ring

theorem integral_norm_rpow_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α R : ℝ} (hd : 0 < Module.finrank ℝ E) (hα : -(Module.finrank ℝ E : ℝ) < α)
    (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball 0 R) μ ∧
      (∫ x in Metric.ball 0 R, ‖x‖ ^ α ∂μ) =
        (Module.finrank ℝ E : ℝ) * (μ (Metric.ball 0 1)).toReal *
          R ^ ((Module.finrank ℝ E : ℝ) + α) / ((Module.finrank ℝ E : ℝ) + α) :=
  integral_norm_rpow_ball_aux (E := E) (μ := μ)
    (instNontrivial := Module.nontrivial_of_finrank_pos hd) hd hα hR

end MeasureTheory
