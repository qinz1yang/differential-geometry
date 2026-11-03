module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open Set MeasureTheory intervalIntegral

theorem action_lineMap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (φ : ℝ → ℝ) {Cg Cs L : ℝ} (hL : 0 < L)
    (hAc : ContinuousOn A (Icc 0 L))
    (hA : ∀ s ∈ Icc 0 L, ‖A s‖ ≤ Cg)
    (hφc : ContinuousOn φ (Icc 0 L))
    (hφ : ∀ s ∈ Icc 0 L, |φ s| ≤ Cs)
    (y z : E) :
    ∫ s in (0 : ℝ)..L,
        ((1 / 2 : ℝ) * inner ℝ (A s ((1 / L) • (z - y))) ((1 / L) • (z - y)) + φ s) ≤
      (Cg / 2) * ‖z - y‖ ^ 2 / L + Cs * L := by
  let v : E := (1 / L) • (z - y)
  have hmem0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hCg : 0 ≤ Cg := (norm_nonneg (A 0)).trans (hA 0 hmem0)
  have hCs : 0 ≤ Cs := (abs_nonneg (φ 0)).trans (hφ 0 hmem0)
  have hvnorm : ‖v‖ = ‖z - y‖ / L := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), one_div,
      inv_mul_eq_div]
  have hpoint : ∀ s ∈ Icc 0 L,
      (1 / 2 : ℝ) * inner ℝ (A s v) v + φ s ≤
        (Cg / 2) * (‖z - y‖ / L) ^ 2 + Cs := by
    intro s hs
    have hinner : inner ℝ (A s v) v ≤ Cg * ‖v‖ ^ 2 := by
      calc
        inner ℝ (A s v) v ≤ ‖A s v‖ * ‖v‖ := real_inner_le_norm _ _
        _ ≤ (‖A s‖ * ‖v‖) * ‖v‖ := by
          gcongr
          exact (A s).le_opNorm v
        _ = ‖A s‖ * (‖v‖ * ‖v‖) := by ring
        _ ≤ Cg * (‖v‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right (hA s hs) (mul_nonneg (norm_nonneg v) (norm_nonneg v))
        _ = Cg * ‖v‖ ^ 2 := by ring
    have hkin : (1 / 2 : ℝ) * inner ℝ (A s v) v ≤ (Cg / 2) * ‖v‖ ^ 2 := by
      calc
        (1 / 2 : ℝ) * inner ℝ (A s v) v ≤ (1 / 2) * (Cg * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
        _ = (Cg / 2) * ‖v‖ ^ 2 := by ring
    have hφs : φ s ≤ Cs := (le_abs_self (φ s)).trans (hφ s hs)
    rw [hvnorm] at hkin
    linarith
  have hcontKin : ContinuousOn (fun s : ℝ => (1 / 2 : ℝ) * inner ℝ (A s v) v)
      (Icc 0 L) :=
    continuousOn_const.mul
      ((hAc.clm_apply continuousOn_const).inner continuousOn_const)
  have hcont : ContinuousOn (fun s : ℝ =>
      (1 / 2 : ℝ) * inner ℝ (A s v) v + φ s) (Icc 0 L) :=
    hcontKin.add hφc
  have hint : IntervalIntegrable (fun s : ℝ =>
      (1 / 2 : ℝ) * inner ℝ (A s v) v + φ s) volume 0 L :=
    hcont.intervalIntegrable_of_Icc hL.le
  have hconstInt : IntervalIntegrable (fun _ : ℝ =>
      (Cg / 2) * (‖z - y‖ / L) ^ 2 + Cs) volume 0 L :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hL.le hint hconstInt hpoint
  calc
    ∫ s in (0 : ℝ)..L,
        ((1 / 2 : ℝ) * inner ℝ (A s ((1 / L) • (z - y))) ((1 / L) • (z - y)) + φ s) ≤
        ∫ _s in (0 : ℝ)..L, ((Cg / 2) * (‖z - y‖ / L) ^ 2 + Cs) := hmono
    _ = (Cg / 2) * ‖z - y‖ ^ 2 / L + Cs * L := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [hL.ne', div_pow]

end DifferentialGeometry.Analysis.Calculus

end
