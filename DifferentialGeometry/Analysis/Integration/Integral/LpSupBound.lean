module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis

variable {X : Type*} [MeasurableSpace X]

theorem integral_rpow_root_le_integral_rpow_root_mul_const_rpow
    (mu : Measure X) {u : X → ℝ}
    (hpos : ∀ x, 0 < u x) {p q C : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hC : 0 < C)
    (hup : Integrable (fun x => u x ^ p) mu)
    (huq : Integrable (fun x => u x ^ q) mu)
    (hbound : ∀ᵐ x ∂mu, u x ≤ C) :
    (∫ x, u x ^ q ∂mu) ^ (1 / q) ≤
      ((∫ x, u x ^ p ∂mu) ^ (1 / p)) ^ (p / q) * C ^ (1 - p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  let P : ℝ := ∫ x, u x ^ p ∂mu
  let Q : ℝ := ∫ x, u x ^ q ∂mu
  have hP : 0 ≤ P := by
    dsimp only [P]
    exact integral_nonneg fun x => Real.rpow_nonneg (hpos x).le p
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact integral_nonneg fun x => Real.rpow_nonneg (hpos x).le q
  have hpoint : ∀ᵐ x ∂mu, u x ^ q ≤ C ^ (q - p) * u x ^ p := by
    filter_upwards [hbound] with x hx
    have hux : 0 < u x := hpos x
    have hpow : u x ^ (q - p) ≤ C ^ (q - p) :=
      Real.rpow_le_rpow hux.le hx (sub_nonneg.mpr hpq)
    calc
      u x ^ q = u x ^ (p + (q - p)) := by ring_nf
      _ = u x ^ p * u x ^ (q - p) := Real.rpow_add hux p (q - p)
      _ ≤ u x ^ p * C ^ (q - p) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hux.le p)
      _ = C ^ (q - p) * u x ^ p := by ring
  have hmoment : Q ≤ C ^ (q - p) * P := by
    calc
      Q = ∫ x, u x ^ q ∂mu := rfl
      _ ≤ ∫ x, C ^ (q - p) * u x ^ p ∂mu :=
        integral_mono_ae huq (hup.const_mul _) hpoint
      _ = C ^ (q - p) * P := integral_const_mul _ _
  have hroot := Real.rpow_le_rpow hQ hmoment (div_nonneg zero_le_one hq.le)
  calc
    Q ^ (1 / q) ≤ (C ^ (q - p) * P) ^ (1 / q) := hroot
    _ = C ^ ((q - p) / q) * P ^ (1 / q) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) hP,
        ← Real.rpow_mul hC.le,
        show (q - p) * (1 / q) = (q - p) / q by ring]
    _ = C ^ (1 - p / q) * P ^ (1 / q) := by
      rw [show (q - p) / q = 1 - p / q by
        field_simp [hq.ne']]
    _ = C ^ (1 - p / q) * (P ^ (1 / p)) ^ (p / q) := by
      have hPexp : P ^ (1 / q) = (P ^ (1 / p)) ^ (p / q) := by
        rw [show 1 / q = (1 / p) * (p / q) by
          field_simp [hp.ne', hq.ne']]
        rw [Real.rpow_mul hP]
      rw [hPexp]
    _ = ((P ^ (1 / p)) ^ (p / q)) * C ^ (1 - p / q) := by ring
    _ = ((∫ x, u x ^ p ∂mu) ^ (1 / p)) ^ (p / q) *
        C ^ (1 - p / q) := by
      dsimp only [P]

end DifferentialGeometry.Analysis
