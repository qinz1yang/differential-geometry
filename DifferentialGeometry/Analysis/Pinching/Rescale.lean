module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

private theorem rescalePinchingFunction_le_phi_one_mul_max_of_one_le_le
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi) {Q C u : ℝ}
    (hQ : 1 ≤ Q) (hu1 : 1 ≤ u) (hu : u ≤ max C 1) :
    rescalePinchingFunction Q Phi u ≤ Phi 1 * max C 1 := by
  have ht1 : (1 : ℝ) ≤ Q * u := one_le_mul_of_one_le_of_one_le hQ hu1
  have hquot := hPhi.quotientAntitoneOn (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show Q * u ∈ Set.Ioi 0 from lt_of_lt_of_le zero_lt_one ht1) ht1
  have hquot' : Phi (Q * u) / (Q * u) ≤ Phi 1 := by simpa using hquot
  have hkey : Q⁻¹ * Phi (Q * u) = u * (Phi (Q * u) / (Q * u)) := by
    field_simp
  calc rescalePinchingFunction Q Phi u = Q⁻¹ * Phi (Q * u) := rfl
    _ = u * (Phi (Q * u) / (Q * u)) := hkey
    _ ≤ u * Phi 1 := mul_le_mul_of_nonneg_left hquot' (le_trans zero_le_one hu1)
    _ ≤ max C 1 * Phi 1 := mul_le_mul_of_nonneg_right hu (le_of_lt (hPhi.pos 1))
    _ = Phi 1 * max C 1 := by ring

private theorem rescalePinchingFunction_le_phi_one_mul_max_of_le_one
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi) {Q C u : ℝ}
    (hQ : 1 ≤ Q) (hu1 : u ≤ 1) :
    rescalePinchingFunction Q Phi u ≤ Phi 1 * max C 1 := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have hQu : Q * u ≤ Q := by nlinarith
  have hinv : (0 : ℝ) ≤ Q⁻¹ := le_of_lt (inv_pos.mpr hQpos)
  have hquot := hPhi.quotientAntitoneOn (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show Q ∈ Set.Ioi 0 from hQpos) hQ
  have hquot' : Phi Q / Q ≤ Phi 1 := by simpa using hquot
  have hM : Phi 1 ≤ Phi 1 * max C 1 := by
    nlinarith [hPhi.pos 1, le_max_right C 1]
  calc rescalePinchingFunction Q Phi u = Q⁻¹ * Phi (Q * u) := rfl
    _ ≤ Q⁻¹ * Phi Q := mul_le_mul_of_nonneg_left (hPhi.mono hQu) hinv
    _ = Phi Q / Q := by rw [div_eq_inv_mul]
    _ ≤ Phi 1 := hquot'
    _ ≤ Phi 1 * max C 1 := hM

theorem rescalePinchingFunction_le_phi_one_mul_max
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi) {Q C u : ℝ}
    (hQ : 1 ≤ Q) (hu : u ≤ max C 1) :
    rescalePinchingFunction Q Phi u ≤ Phi 1 * max C 1 := by
  rcases le_or_gt 1 u with h1 | h1
  · exact rescalePinchingFunction_le_phi_one_mul_max_of_one_le_le hPhi hQ h1 hu
  · exact rescalePinchingFunction_le_phi_one_mul_max_of_le_one hPhi hQ h1.le

theorem rescalePinchingFunction_le_of_half_le {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) {lam : ℝ} (hlam : 1 / 2 ≤ lam) (u : ℝ) :
    rescalePinchingFunction lam Phi u ≤ 2 * Phi u + 2 * Phi 0 := by
  have hp0 := hPhi.pos 0
  have hpu := hPhi.pos u
  rcases le_or_gt 1 lam with h1 | h1
  · have := hPhi.rescale_le h1 u
    linarith
  · have hlam0 : 0 < lam := by linarith
    have hinv : lam⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlam0 (by norm_num)]
      linarith
    have hpl := hPhi.pos (lam * u)
    have hbound : Phi (lam * u) ≤ Phi u + Phi 0 := by
      rcases le_or_gt 0 u with hu | hu
      · have := hPhi.mono (show lam * u ≤ u by nlinarith)
        linarith
      · have := hPhi.mono (show lam * u ≤ 0 by nlinarith)
        linarith
    change lam⁻¹ * Phi (lam * u) ≤ _
    calc lam⁻¹ * Phi (lam * u) ≤ 2 * Phi (lam * u) :=
          mul_le_mul_of_nonneg_right hinv hpl.le
      _ ≤ 2 * Phi u + 2 * Phi 0 := by linarith

theorem rescalePinchingFunction_comp (B Q : ℝ) (Phi : ℝ → ℝ) :
    rescalePinchingFunction B (rescalePinchingFunction Q Phi) =
      rescalePinchingFunction (B * Q) Phi := by
  funext u
  simp only [rescalePinchingFunction, mul_inv]
  have harg : Q * (B * u) = B * Q * u := by ring
  rw [harg]
  ring

end DifferentialGeometry.Analysis
