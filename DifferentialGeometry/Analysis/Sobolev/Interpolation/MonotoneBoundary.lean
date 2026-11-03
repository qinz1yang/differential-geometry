module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import DifferentialGeometry.Analysis.Calculus.Interpolation.MonotoneSpline
public import DifferentialGeometry.Analysis.Sobolev.Interpolation.MonotoneInterpolation
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem integral_deriv_comp_piecewise_affine_lift_sq_le
    (ψ g : CircleDeg1Lift) {N : ℕ} (hN : 0 < N)
    (hcell : ∀ i < N, ∀ t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ)),
      g t = ψ (i / (N : ℝ)) +
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * t - i))
    {Kg KΓ : ℝ≥0} (hg : LipschitzWith Kg g) {Γ : ℝ → F} (hΓ : LipschitzWith KΓ Γ) :
    (N : ℝ)⁻¹ * (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g) t‖ ^ 2) ≤
      (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) ^ 2 := by
  exact integral_deriv_comp_piecewise_affine_sq_le
    (ψ := fun t => ψ t) (g := fun t => g t)
    ψ.monotone hN hcell hg hΓ

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem integral_comp_monotone_lift_sub_sq_le_of_grid_knots
    (ψ g : CircleDeg1Lift) (hψ : Continuous ψ) {N : ℕ} (hN : 0 < N)
    (hknots : ∀ i ≤ N, g (i / (N : ℝ)) = ψ (i / (N : ℝ)))
    {Kg KΓ : ℝ≥0} (hg : LipschitzWith Kg g) {Γ : ℝ → F} (hΓ : LipschitzWith KΓ Γ) :
    (N : ℝ) * (∫ t in Icc (0 : ℝ) 1, ‖Γ (g t) - Γ (ψ t)‖ ^ 2) ≤
      (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) ^ 2 := by
  exact integral_comp_monotone_sub_sq_le_of_grid_knots
    (ψ := fun t => ψ t) (g := fun t => g t)
    ψ.monotone hψ g.monotone hg.continuous hN hknots hΓ

end DifferentialGeometry.Analysis

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

theorem integral_Icc_comp_sub_eq_of_periodic {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (d : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, f (t - d)) = ∫ t in Icc (0 : ℝ) 1, f t := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right]
  have h := hf.intervalIntegral_add_eq (-d) 0
  simpa only [zero_add, add_zero, zero_sub, sub_eq_add_neg, add_comm] using h

theorem integral_deriv_comp_sub_sq_eq_of_periodic
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Function.Periodic f 1) (d : ℝ) :
    (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => f (s - d)) t‖ ^ 2) =
      ∫ t in Icc (0 : ℝ) 1, ‖deriv f t‖ ^ 2 := by
  have hder : Function.Periodic (deriv f) 1 := by
    intro t
    have heq : (fun s => f (s + 1)) = f := funext hf
    rw [← deriv_comp_add_const, heq]
  simp only [deriv_comp_sub_const]
  have hper : Function.Periodic (fun t => ‖deriv f t‖ ^ 2) 1 := by
    intro t
    change ‖deriv f (t + 1)‖ ^ 2 = ‖deriv f t‖ ^ 2
    rw [hder]
  exact integral_Icc_comp_sub_eq_of_periodic hper d

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_periodic_spline_boundary_approximation
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ) {Γ : ℝ → F} {KΓ : ℝ≥0}
    (hΓ : LipschitzWith KΓ Γ) (hΓper : Function.Periodic Γ 1) :
    ∃ g : ℕ → CircleDeg1Lift,
      (∀ n, LipschitzWith ((3 * (n + 1) : ℕ) : ℝ≥0) (g n)) ∧
      (∀ (n i : ℕ), i < 3 * (n + 1) → ∀ t ∈ Icc (i / ((3 * (n + 1) : ℕ) : ℝ))
        ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)),
        g n t = ψ (i / ((3 * (n + 1) : ℕ) : ℝ)) +
          (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
            ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) * (((3 * (n + 1) : ℕ) : ℝ) * t - i)) ∧
      (∀ n, g n 0 = ψ 0 ∧ g n (1 / 3) = ψ (1 / 3) ∧ g n (2 / 3) = ψ (2 / 3)) ∧
      (∀ n, Function.Periodic (Γ ∘ g n) 1) ∧
      (∀ n, LipschitzWith (KΓ * ((3 * (n + 1) : ℕ) : ℝ≥0)) (Γ ∘ g n)) ∧
      TendstoUniformly (fun n t => Γ (g n t)) (Γ ∘ ψ) atTop ∧
      (∀ n,
        (((3 * (n + 1) : ℕ) : ℝ))⁻¹ *
          (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g n) t‖ ^ 2) ≤
            (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range (3 * (n + 1)),
              (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
                ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) ^ 2) ∧
      (∀ n,
        (((3 * (n + 1) : ℕ) : ℝ)) *
          (∫ t in Icc (0 : ℝ) 1, ‖Γ (g n t) - Γ (ψ t)‖ ^ 2) ≤
            (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range (3 * (n + 1)),
              (ψ ((i + 1 : ℕ) / ((3 * (n + 1) : ℕ) : ℝ)) -
                ψ (i / ((3 * (n + 1) : ℕ) : ℝ))) ^ 2) ∧
      Tendsto (fun n => (((3 * (n + 1) : ℕ) : ℝ))⁻¹ *
        (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g n) t‖ ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun n => (((3 * (n + 1) : ℕ) : ℝ)) *
        (∫ t in Icc (0 : ℝ) 1, ‖Γ (g n t) - Γ (ψ t)‖ ^ 2)) atTop (𝓝 0) := by
  obtain ⟨g, hLip, hcell, hknots, hmarks, hconv, hsum⟩ :=
    ψ.exists_uniform_piecewise_affine_sequence hψ
  have hper (n : ℕ) : Function.Periodic (Γ ∘ g n) 1 := by
    intro t
    change Γ (g n (t + 1)) = Γ (g n t)
    rw [(g n).map_add_one, hΓper]
  have hder (n : ℕ) := integral_deriv_comp_piecewise_affine_lift_sq_le ψ (g n)
    (show 0 < 3 * (n + 1) by omega) (hcell n) (hLip n) hΓ
  have herr (n : ℕ) := integral_comp_monotone_lift_sub_sq_le_of_grid_knots ψ (g n) hψ
    (show 0 < 3 * (n + 1) by omega) (hknots n) (hLip n) hΓ
  have hlim := hsum.const_mul ((KΓ : ℝ) ^ 2)
  simp only [mul_zero] at hlim
  refine ⟨g, hLip, hcell, hmarks, hper, (fun n => hΓ.comp (hLip n)),
    hΓ.uniformContinuous.comp_tendstoUniformly hconv, hder, herr, ?_, ?_⟩
  · exact squeeze_zero (fun n => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (integral_nonneg fun t => sq_nonneg _)) hder hlim
  · exact squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun t => sq_nonneg _)) herr hlim

end DifferentialGeometry.Analysis

end
