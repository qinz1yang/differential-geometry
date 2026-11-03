module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem exists_prism_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a w n n' e₁ e₂ x : E} {μ L : ℝ}
    (he₁ : inner ℝ e₁ (w - a) = 0) (he₂ : inner ℝ e₂ (w - a) = 0)
    (hbound : ∀ y : E, inner ℝ (w - a) y = 0 → ‖y‖ ≤ |inner ℝ e₁ y| + |inner ℝ e₂ y|)
    (hn : 0 < inner ℝ n (w - a)) (hn' : 0 < inner ℝ n' (w - a))
    (h1 : μ ≤ inner ℝ n (x - a)) (h2 : inner ℝ n' (x - w) ≤ 0)
    (h3 : inner ℝ e₁ (x - a) ≤ L) (h4 : inner ℝ e₂ (x - a) ≤ L)
    (h5 : -(inner ℝ e₁ (x - a) + inner ℝ e₂ (x - a)) ≤ L) :
    ∃ t : ℝ, ∃ y : E, x - a = y + t • (w - a) ∧ ‖y‖ ≤ 4 * L ∧
      (μ - 4 * L * ‖n‖) / inner ℝ n (w - a) ≤ t ∧
      t ≤ 1 + 4 * L * ‖n'‖ / inner ℝ n' (w - a) := by
  set d := w - a with hd
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, inner_zero_right] at hn
    exact lt_irrefl _ hn
  have hdd : 0 < inner ℝ d d := real_inner_self_pos.mpr hd0
  set t := inner ℝ d (x - a) / inner ℝ d d with ht
  set y := x - a - t • d with hy
  have hxy : x - a = y + t • d := by rw [hy]; abel
  have hdy : inner ℝ d y = 0 := by
    rw [hy, inner_sub_right, real_inner_smul_right, ht, div_mul_cancel₀ _ hdd.ne', sub_self]
  have hey : ∀ e : E, inner ℝ e d = 0 → inner ℝ e y = inner ℝ e (x - a) := by
    intro e he
    rw [hxy, inner_add_right, real_inner_smul_right, he, mul_zero, add_zero]
  have hc₁ := hey e₁ he₁
  have hc₂ := hey e₂ he₂
  have hya : ‖y‖ ≤ 4 * L := by
    have hb := hbound y hdy
    rw [hc₁, hc₂] at hb
    have ha₁ : |inner ℝ e₁ (x - a)| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
    have ha₂ : |inner ℝ e₂ (x - a)| ≤ 2 * L := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hny : inner ℝ n y ≤ 4 * L * ‖n‖ := by
    have := real_inner_le_norm n y
    nlinarith [norm_nonneg n]
  have hny' : -(4 * L * ‖n'‖) ≤ inner ℝ n' y := by
    have := abs_real_inner_le_norm n' y
    have h' := neg_abs_le (inner ℝ n' y)
    nlinarith [norm_nonneg n']
  refine ⟨t, y, hxy, hya, ?_, ?_⟩
  · rw [div_le_iff₀ hn]
    have hsplit : inner ℝ n (x - a) = inner ℝ n y + t * inner ℝ n d := by
      rw [hxy, inner_add_right, real_inner_smul_right]
    linarith
  · have hxw : x - w = y + (t - 1) • d := by
      have h' : x - w = (x - a) - d := by rw [hd]; abel
      rw [h', hxy, sub_smul, one_smul]
      abel
    have hsplit : inner ℝ n' (x - w) = inner ℝ n' y + (t - 1) * inner ℝ n' d := by
      rw [hxw, inner_add_right, real_inner_smul_right]
    have hle : (t - 1) * inner ℝ n' d ≤ 4 * L * ‖n'‖ := by linarith
    have : t - 1 ≤ 4 * L * ‖n'‖ / inner ℝ n' d := by rw [le_div_iff₀ hn']; linarith
    linarith

end DifferentialGeometry.Analysis.InnerProductSpace
