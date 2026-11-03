module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalization_stability_of_inner_perturbation
    (g gRef h : E →L[ℝ] E →L[ℝ] ℝ)
    (htie : ∀ v w, g v w = gRef v w + h v w)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hbound : ∀ v w, |h v w| ≤ δ * Real.sqrt (gRef v v) * Real.sqrt (gRef w w))
    (v : E) (hv : gRef v v = 1) :
    let e := (Real.sqrt (g v v))⁻¹ • v
    g e e = 1 ∧
      (∀ z : E, (g e z) • e = (g v z / g v v) • v) ∧
      Real.sqrt (gRef (e - v) (e - v)) ≤ 2 * δ := by
  have hδ0 : 0 ≤ δ := by
    have hh := hbound v v
    rw [hv, Real.sqrt_one, mul_one, mul_one] at hh
    exact (abs_nonneg ((h v) v)).trans hh
  have hclose : |g v v - 1| ≤ δ := by
    have h := hbound v v
    rw [hv, Real.sqrt_one, mul_one, mul_one] at h
    rw [htie v v, hv, add_sub_cancel_left]
    exact h
  have hlow : 1 - δ ≤ g v v := by
    linarith [(abs_le.mp hclose).1]
  have hhigh : g v v ≤ 1 + δ := by
    linarith [(abs_le.mp hclose).2]
  let s := Real.sqrt (g v v)
  have hs2 : s ^ 2 = g v v := Real.sq_sqrt (by linarith)
  have hslo : 1 - δ ≤ s := by
    have h := (Real.le_sqrt (by linarith) (by linarith)).mpr
      (show (1 - δ) ^ 2 ≤ 1 - δ by nlinarith)
    exact h.trans (Real.sqrt_le_sqrt hlow)
  have hshi : s ≤ 1 + δ := by
    have h : Real.sqrt (1 + δ) ≤ 1 + δ :=
      (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    exact (Real.sqrt_le_sqrt hhigh).trans h
  have hs0 : 0 < s := by linarith
  have hsdiff : |s - 1| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hi : |s⁻¹ - 1| ≤ 2 * δ := by
    have he : s⁻¹ - 1 = (1 - s) / s := by field_simp
    rw [he, abs_div, abs_of_pos hs0, abs_sub_comm]
    apply (div_le_iff₀ hs0).mpr
    have hm := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ s by linarith) hδ0
    nlinarith
  dsimp only
  constructor
  · simp only [map_smul, smul_apply]
    change s⁻¹ * (s⁻¹ * g v v) = 1
    rw [← hs2]
    field_simp
  constructor
  · intro z
    rw [map_smul, smul_apply, smul_smul]
    change (s⁻¹ * g v z * s⁻¹) • v = (g v z / g v v) • v
    congr 1
    rw [← hs2]
    field_simp
  · have he : s⁻¹ • v - v = (s⁻¹ - 1) • v := by rw [sub_smul, one_smul]
    rw [he]
    change Real.sqrt (gRef ((s⁻¹ - 1) • v) ((s⁻¹ - 1) • v)) ≤ 2 * δ
    simp only [map_smul, smul_apply]
    change Real.sqrt ((s⁻¹ - 1) * ((s⁻¹ - 1) * gRef v v)) ≤ 2 * δ
    have hcoe : (s⁻¹ - 1) * ((s⁻¹ - 1) * gRef v v) = (s⁻¹ - 1) ^ 2 := by
      rw [hv, mul_one]
      ring
    rw [hcoe, Real.sqrt_sq_eq_abs]
    exact hi

end DifferentialGeometry.Analysis.InnerProductSpace

end
