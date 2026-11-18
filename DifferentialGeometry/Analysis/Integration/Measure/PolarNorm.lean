/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

@[expose] public section

open Set MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported ENNReal NNReal

namespace DifferentialGeometry.Analysis.Integration.Measure

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def radialTruncation (v : E) : E := (max 1 ‖v‖)⁻¹ • v

private theorem continuous_radialTruncation : Continuous (radialTruncation (E := E)) := by
  exact ((continuous_const.max continuous_norm).inv₀
    (fun x ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)))).smul continuous_id

private theorem radialTruncation_zero : radialTruncation (0 : E) = 0 := by
  simp [radialTruncation]

private theorem norm_radialTruncation_le_one (v : E) : ‖radialTruncation v‖ ≤ 1 := by
  have hc : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [radialTruncation, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
  exact (inv_mul_le_iff₀ hc).mpr (by simp)

private theorem norm_sub_radialTruncation_le (u v : E) (hu : ‖u‖ ≤ 1) :
    ‖u - radialTruncation v‖ ≤ 2 * ‖u - v‖ := by
  by_cases hv : ‖v‖ ≤ 1
  · simp only [radialTruncation, max_eq_left hv, inv_one, one_smul]
    linarith [norm_nonneg (u - v)]
  have hvpos : 0 < ‖v‖ := lt_trans zero_lt_one (lt_of_not_ge hv)
  have hret : ‖v - radialTruncation v‖ = ‖v‖ - 1 := by
    rw [radialTruncation, max_eq_right (le_of_not_ge hv)]
    have heq : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by module
    rw [heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ((inv_le_one₀ hvpos).mpr (le_of_not_ge hv)))]
    rw [sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']
  have hnv : ‖v‖ - 1 ≤ ‖u - v‖ := by
    have htri := norm_add_le (v - u) u
    rw [sub_add_cancel, norm_sub_rev v u] at htri
    linarith
  calc
    ‖u - radialTruncation v‖ ≤ ‖u - v‖ + ‖v - radialTruncation v‖ :=
      by simpa only [sub_add_sub_cancel] using norm_add_le (u - v) (v - radialTruncation v)
    _ ≤ 2 * ‖u - v‖ := by rw [hret]; linarith

theorem measureReal_univ_le_of_unit_polar_tests
    {X : Type*} [TopologicalSpace X] [NormalSpace X] [R1Space X]
    [WeaklyLocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [FiniteDimensional ℝ E] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (ν : X → E) (hν : AEStronglyMeasurable ν μ)
    (hunit : ∀ᵐ x ∂μ, ‖ν x‖ = 1) (C : ℝ)
    (hbound : ∀ f : C_c(X, E), (∀ x, ‖f x‖ ≤ 1) →
      |∫ x, inner ℝ (ν x) (f x) ∂μ| ≤ C) : μ.real univ ≤ C := by
  have hνint : Integrable ν μ :=
    (integrable_const (1 : ℝ)).mono' hν (hunit.mono fun _ hx ↦ hx.le)
  apply le_iff_forall_pos_le_add.mpr
  intro ε hε
  obtain ⟨g, hgc, hge, hgt, hgi⟩ :=
    hνint.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  let f : C_c(X, E) :=
    ⟨⟨fun x ↦ radialTruncation (g x), continuous_radialTruncation.comp hgt⟩,
      hgc.comp_left radialTruncation_zero⟩
  have hfunit : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ norm_radialTruncation_le_one (g x)
  have hfi : Integrable f μ := f.integrable
  have hinner : Integrable (fun x ↦ inner ℝ (ν x) (f x)) μ := by
    apply hfi.norm.mono' (hν.inner f.continuous.aestronglyMeasurable)
    filter_upwards [hunit] with x hx
    exact (norm_inner_le_norm _ _).trans (by rw [hx, one_mul])
  have herr : (∫ x, ‖ν x - f x‖ ∂μ) ≤ ε := by
    calc
      _ ≤ ∫ x, 2 * ‖ν x - g x‖ ∂μ := by
        apply integral_mono_ae (hνint.sub hfi).norm ((hνint.sub hgi).norm.const_mul 2)
        filter_upwards [hunit] with x hx
        exact norm_sub_radialTruncation_le (ν x) (g x) hx.le
      _ = 2 * ∫ x, ‖ν x - g x‖ ∂μ := integral_const_mul _ _
      _ ≤ ε := by linarith
  have hpoint : ∀ᵐ x ∂μ, (1 : ℝ) - inner ℝ (ν x) (f x) ≤ ‖ν x - f x‖ := by
    filter_upwards [hunit] with x hx
    have hi : inner ℝ (ν x) (ν x) = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
    rw [← hi, ← inner_sub_right]
    exact (real_inner_le_norm _ _).trans (by rw [hx, one_mul])
  have hi := integral_mono_ae ((integrable_const (1 : ℝ)).sub hinner) (hνint.sub hfi).norm hpoint
  change (∫ x, (1 : ℝ) - inner ℝ (ν x) (f x) ∂μ) ≤ (∫ x, ‖ν x - f x‖ ∂μ) at hi
  rw [integral_sub (integrable_const _) hinner, integral_const, smul_eq_mul, mul_one] at hi
  have hb := hbound f hfunit
  have hle := le_abs_self (∫ x, inner ℝ (ν x) (f x) ∂μ)
  change μ.real univ ≤ C + ε
  linarith

end

end DifferentialGeometry.Analysis.Integration.Measure
