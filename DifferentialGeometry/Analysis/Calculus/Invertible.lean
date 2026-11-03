module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Basic.Complex.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem isInvertible_fderiv_of_eventually_close_to_smul_id
    {F : ℂ → ℂ} {T : ℂ → ℂ →L[ℝ] ℂ} {a : ℂ} {m : ℕ}
    (hT : ContinuousAt T a) (hTa : T a = ContinuousLinearMap.id ℝ ℂ)
    (hF : ∀ᶠ z in 𝓝 a,
      fderiv ℝ F z = T z ∘ ((z - a) ^ m • ContinuousLinearMap.id ℝ ℂ)) :
    ∃ r > 0, ∀ z, 0 < ‖z - a‖ → ‖z - a‖ < r →
      (fderiv ℝ F z).IsInvertible ∧
      ∀ v, (1 / 2 : ℝ) * ‖z - a‖ ^ m * ‖v‖ ≤ ‖fderiv ℝ F z v‖ ∧
        ‖fderiv ℝ F z v‖ ≤ (3 / 2 : ℝ) * ‖z - a‖ ^ m * ‖v‖ := by
  have hnear : ∀ᶠ z in 𝓝 a, ‖T z - ContinuousLinearMap.id ℝ ℂ‖ < (1 / 2 : ℝ) := by
    have hnorm : ContinuousAt (fun z => ‖T z - ContinuousLinearMap.id ℝ ℂ‖) a :=
      (hT.sub continuousAt_const).norm
    change (fun z : ℂ => ‖T z - ContinuousLinearMap.id ℝ ℂ‖) ⁻¹'
      Set.Iio (1 / 2 : ℝ) ∈ 𝓝 a
    apply hnorm.preimage_mem_nhds
    exact Iio_mem_nhds (by simp only [hTa, sub_self, norm_zero]; norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hF.and hnear)
  refine ⟨r, hr, ?_⟩
  intro z hz0 hzr
  obtain ⟨hFz, hTz⟩ := hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hzr))
  have heval (v : ℂ) : fderiv ℝ F z v = T z ((z - a) ^ m • v) := by
    rw [hFz]
    rfl
  have herr (w : ℂ) : ‖T z w - w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    calc
      _ = ‖(T z - ContinuousLinearMap.id ℝ ℂ) w‖ := rfl
      _ ≤ ‖T z - ContinuousLinearMap.id ℝ ℂ‖ * ‖w‖ :=
        (T z - ContinuousLinearMap.id ℝ ℂ).le_opNorm w
      _ ≤ (1 / 2 : ℝ) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hTz.le (norm_nonneg w)
  have hupper (w : ℂ) : ‖T z w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
    have ht := norm_le_norm_sub_add (T z w) w
    linarith [herr w]
  have hlower (w : ℂ) : (1 / 2 : ℝ) * ‖w‖ ≤ ‖T z w‖ := by
    have ht := norm_le_norm_sub_add w (T z w)
    rw [norm_sub_rev] at ht
    linarith [herr w]
  have hbounds (v : ℂ) :
      (1 / 2 : ℝ) * ‖z - a‖ ^ m * ‖v‖ ≤ ‖fderiv ℝ F z v‖ ∧
        ‖fderiv ℝ F z v‖ ≤ (3 / 2 : ℝ) * ‖z - a‖ ^ m * ‖v‖ := by
    rw [heval]
    constructor
    · simpa only [norm_smul, norm_pow, mul_assoc] using hlower ((z - a) ^ m • v)
    · simpa only [norm_smul, norm_pow, mul_assoc] using hupper ((z - a) ^ m • v)
  have hkpos : 0 < (1 / 2 : ℝ) * ‖z - a‖ ^ m :=
    mul_pos (by norm_num) (pow_pos hz0 _)
  have hinj : Function.Injective (fderiv ℝ F z) := by
    intro v w hvw
    have hzero : fderiv ℝ F z (v - w) = 0 := by
      rw [map_sub, hvw, sub_self]
    have hbound := (hbounds (v - w)).1
    rw [hzero, norm_zero] at hbound
    have hnorm : ‖v - w‖ = 0 := by nlinarith [norm_nonneg (v - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hbij : Function.Bijective (fderiv ℝ F z) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hbij).toContinuousLinearEquiv
  have he : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ F z := by
    ext v
    rfl
  exact ⟨⟨e, he⟩, hbounds⟩

theorem norm_fderiv_sub_smul_id_le_of_eventually_close_to_smul_id
    {F : ℂ → ℂ} {T : ℂ → ℂ →L[ℝ] ℂ} {a : ℂ} {m : ℕ}
    (hT : DifferentiableAt ℝ T a) (hTa : T a = ContinuousLinearMap.id ℝ ℂ)
    (hF : ∀ᶠ z in 𝓝 a,
      fderiv ℝ F z = T z ∘ ((z - a) ^ m • ContinuousLinearMap.id ℝ ℂ)) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ z, ‖z - a‖ < r → ∀ v : ℂ,
        ‖fderiv ℝ F z v - (z - a) ^ m * v‖ ≤
          C * ‖z - a‖ ^ (m + 1) * ‖v‖ := by
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp hT.isBigO_sub
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hF.and hbound)
  refine ⟨C, r, hC, hr, ?_⟩
  intro z hz v
  obtain ⟨hFz, hTz⟩ := hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hz))
  calc
    ‖fderiv ℝ F z v - (z - a) ^ m * v‖ =
        ‖T z ((z - a) ^ m • v) - (z - a) ^ m • v‖ := by
      rw [hFz]
      change ‖(T z) (((z - a) ^ m • ContinuousLinearMap.id ℝ ℂ) v) - (z - a) ^ m * v‖ =
        ‖(T z) ((z - a) ^ m • v) - (z - a) ^ m • v‖
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    _ = ‖(T z - T a) ((z - a) ^ m • v)‖ := by
      rw [hTa]
      rfl
    _ ≤ ‖T z - T a‖ * ‖(z - a) ^ m • v‖ := (T z - T a).le_opNorm _
    _ ≤ (C * ‖z - a‖) * ‖(z - a) ^ m • v‖ :=
      mul_le_mul_of_nonneg_right hTz (norm_nonneg _)
    _ = C * ‖z - a‖ ^ (m + 1) * ‖v‖ := by
      rw [norm_smul, norm_pow, pow_succ]
      ring

end DifferentialGeometry.Analysis
