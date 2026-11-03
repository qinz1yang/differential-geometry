module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace DifferentialGeometry.Analysis.ENNReal

theorem ofReal_le_of_antitone_le_upper_bound {V : ℝ → ℝ≥0∞} {μ : ℝ≥0∞}
    {τ τstar v C ρ η : ℝ} (hτ : τ ≤ τstar)
    (hanti : ∀ ⦃s t : ℝ⦄, τ ≤ s → s ≤ t → t ≤ τstar → V t ≤ V s)
    (hlo : ENNReal.ofReal v ≤ V τstar)
    (hup : V τ ≤ ENNReal.ofReal (C / ρ ^ 3) * μ + ENNReal.ofReal η)
    (hη : 0 ≤ η) (heta : η < v) (hC : 0 < C) (hρ : 0 < ρ) :
    ENNReal.ofReal ((v - η) / C * ρ ^ 3) ≤ μ := by
  have hchain : ENNReal.ofReal v ≤ ENNReal.ofReal (C / ρ ^ 3) * μ + ENNReal.ofReal η :=
    (hlo.trans (hanti le_rfl hτ le_rfl)).trans hup
  have hvsub : 0 ≤ v - η := sub_nonneg.mpr heta.le
  have hsplit : ENNReal.ofReal v = ENNReal.ofReal (v - η) + ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add hvsub hη, sub_add_cancel]
  have hsub : ENNReal.ofReal (v - η) ≤ ENNReal.ofReal (C / ρ ^ 3) * μ := by
    rw [hsplit] at hchain
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hchain
  have hρ3 : 0 < ρ ^ 3 := pow_pos hρ 3
  have hone : C / ρ ^ 3 * (ρ ^ 3 / C) = 1 := by
    field_simp
  calc
    ENNReal.ofReal ((v - η) / C * ρ ^ 3) =
        ENNReal.ofReal (v - η) * ENNReal.ofReal (ρ ^ 3 / C) := by
      rw [show (v - η) / C * ρ ^ 3 = (v - η) * (ρ ^ 3 / C) by field_simp]
      rw [ENNReal.ofReal_mul hvsub]
    _ ≤ (ENNReal.ofReal (C / ρ ^ 3) * μ) * ENNReal.ofReal (ρ ^ 3 / C) :=
      mul_le_mul_left hsub _
    _ = μ := by
      have hcombine :
          ENNReal.ofReal (C / ρ ^ 3) * ENNReal.ofReal (ρ ^ 3 / C) = 1 := by
        rw [← ENNReal.ofReal_mul (div_nonneg hC.le hρ3.le), hone, _root_.ENNReal.ofReal_one]
      calc
        (ENNReal.ofReal (C / ρ ^ 3) * μ) * ENNReal.ofReal (ρ ^ 3 / C) =
            (ENNReal.ofReal (C / ρ ^ 3) * ENNReal.ofReal (ρ ^ 3 / C)) * μ := by ring
        _ = 1 * μ := by rw [hcombine]
        _ = μ := one_mul μ

end DifferentialGeometry.Analysis.ENNReal
