module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.EMetricSpace.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry

theorem exists_noncollapsed_radius_enlargement_of_monotone_balls
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : ℕ)
    (ball : α → ℝ → Set α) (P : α → ℝ → Prop)
    (hmono : ∀ p {r s : ℝ}, r ≤ s → ball p r ⊆ ball p s)
    (hP : ∀ p {r s : ℝ}, 0 < s → s ≤ r → P p r → P p s)
    {κ ρ σ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' = κ * min 1 (ρ / σ) ^ d ∧
      ((∀ p r, 0 < r → r ≤ ρ → P p r →
          ENNReal.ofReal (κ * r ^ d) ≤ μ (ball p r)) →
        ∀ p r, 0 < r → r ≤ σ → P p r →
          ENNReal.ofReal (κ' * r ^ d) ≤ μ (ball p r)) := by
  let a : ℝ := min 1 (ρ / σ)
  have ha : 0 < a := lt_min one_pos (div_pos hρ hσ)
  have ha1 : a ≤ 1 := min_le_left _ _
  have haσ : a * σ ≤ ρ := (le_div_iff₀ hσ).mp (min_le_right _ _)
  refine ⟨κ * a ^ d, mul_pos hκ (pow_pos ha d), rfl, ?_⟩
  intro hsmall p r hr hrσ hPr
  have har : a * r ≤ r := mul_le_of_le_one_left hr.le ha1
  have harρ : a * r ≤ ρ :=
    (mul_le_mul_of_nonneg_left hrσ ha.le).trans haσ
  have hstep := hsmall p (a * r) (mul_pos ha hr) harρ (hP p (mul_pos ha hr) har hPr)
  have hpow : κ * a ^ d * r ^ d = κ * (a * r) ^ d := by
    rw [mul_pow]
    ring
  calc
    ENNReal.ofReal (κ * a ^ d * r ^ d) =
        ENNReal.ofReal (κ * (a * r) ^ d) := by rw [hpow]
    _ ≤ μ (ball p (a * r)) := hstep
    _ ≤ μ (ball p r) := measure_mono (hmono p har)

theorem exists_noncollapsed_radius_enlargement {α : Type*}
    [PseudoEMetricSpace α] [MeasurableSpace α] (μ : Measure α) (d : ℕ)
    {κ ρ σ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' = κ * min 1 (ρ / σ) ^ d ∧
      ((∀ p r, 0 < r → r ≤ ρ →
          ENNReal.ofReal (κ * r ^ d) ≤ μ (Metric.eball p (ENNReal.ofReal r))) →
        ∀ p r, 0 < r → r ≤ σ →
          ENNReal.ofReal (κ' * r ^ d) ≤ μ (Metric.eball p (ENNReal.ofReal r))) := by
  simpa using exists_noncollapsed_radius_enlargement_of_monotone_balls μ d
    (fun p r => Metric.eball p (ENNReal.ofReal r)) (fun _ _ => True)
    (fun _ _ _ hrs => Metric.eball_subset_eball (ENNReal.ofReal_le_ofReal hrs))
    (fun _ _ _ _ _ _ => trivial) hκ hρ hσ

end DifferentialGeometry
