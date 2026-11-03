module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Measure

open Set MeasureTheory

theorem integral_mul_log_ge_const_mul_log_mul_measure
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [instμ : IsFiniteMeasure μ]
    {f : X → ℝ} (hf : ∀ x, 0 < f x) (_hfint : Integrable f μ)
    (hflogint : Integrable (fun x => f x * Real.log (f x * μ.real univ)) μ)
    {B : Set X} (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c)
    (hcB : ∀ x ∈ B, c ≤ f x) (hcA : 1 ≤ c * μ.real univ) :
    c * Real.log (c * μ.real univ) * (μ B).toReal - 1 ≤
      ∫ x, f x * Real.log (f x * μ.real univ) ∂μ := by
  set A := μ.real univ with hAdef
  have hA : 0 < A := by nlinarith [hc, hcA]
  let φ : X → ℝ := fun x => B.indicator (fun _ => c * Real.log (c * A)) x + -(1 / A)
  have hφint : Integrable φ μ :=
    ((integrable_const _).indicator hB).add (integrable_const _)
  have hlogc : 0 ≤ Real.log (c * A) := Real.log_nonneg hcA
  have hpt : ∀ x, φ x ≤ f x * Real.log (f x * A) := by
    intro x
    by_cases hx : x ∈ B
    · simp only [φ, Set.indicator_of_mem hx]
      have hfx := hcB x hx
      have hle : Real.log (c * A) ≤ Real.log (f x * A) :=
        Real.log_le_log (mul_pos hc hA) (mul_le_mul_of_nonneg_right hfx hA.le)
      have h1 : c * Real.log (c * A) ≤ f x * Real.log (f x * A) :=
        mul_le_mul hfx hle hlogc (le_of_lt (hf x))
      have h2 : 0 ≤ 1 / A := by positivity
      linarith
    · simp only [φ, Set.indicator_of_notMem hx, zero_add]
      have hml := Real.self_sub_one_le_mul_log (mul_pos (hf x) hA).le
      have heq : f x * Real.log (f x * A) = (f x * A * Real.log (f x * A)) / A := by
        field_simp
      rw [heq, le_div_iff₀ hA]
      have hneg : -(1 / A) * A = -1 := by field_simp
      rw [hneg]
      nlinarith [(hf x).le, hA.le]
  have hmono := integral_mono hφint hflogint hpt
  have hφval : ∫ x, φ x ∂μ = c * Real.log (c * A) * (μ B).toReal - 1 := by
    simp only [φ]
    rw [integral_add ((integrable_const _).indicator hB) (integrable_const _),
      integral_indicator hB, setIntegral_const, integral_const]
    simp only [smul_eq_mul, measureReal_def]
    have hAμ : (μ Set.univ).toReal = A := by rw [hAdef]; rfl
    rw [hAμ]
    field_simp
    ring
  rw [← hφval]
  exact hmono

end DifferentialGeometry.Analysis.Integration.Measure
