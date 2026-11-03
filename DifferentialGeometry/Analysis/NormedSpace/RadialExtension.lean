module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter
open scoped Topology

theorem not_exists_continuous_extension_normalize {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ ∃ F : E → Metric.sphere (0 : E) 1, Continuous F ∧
      ∀ x (hx : x ≠ 0), F x = ⟨‖x‖⁻¹ • x, by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩ := by
  rintro ⟨F, hF, hagree⟩
  have key : ∀ w : Metric.sphere (0 : E) 1, F 0 = w := by
    intro w
    have hw : ‖(w : E)‖ = 1 := by
      rw [← dist_zero_right]
      exact w.2
    have hw0 : (w : E) ≠ 0 := by
      rw [← norm_ne_zero_iff, hw]
      norm_num
    have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1 : ℝ) := fun n => by positivity
    have htend : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ)) • (w : E)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h.smul_const (w : E)
    have hlim : Tendsto (fun n : ℕ => F ((1 / (n + 1 : ℝ)) • (w : E))) atTop (𝓝 (F 0)) :=
      hF.continuousAt.tendsto.comp htend
    have hval : ∀ n : ℕ, F ((1 / (n + 1 : ℝ)) • (w : E)) = w := by
      intro n
      rw [hagree _ (smul_ne_zero (hpos n).ne' hw0)]
      refine Subtype.ext ?_
      change ‖(1 / (n + 1 : ℝ)) • (w : E)‖⁻¹ • ((1 / (n + 1 : ℝ)) • (w : E)) = (w : E)
      have hnorm : ‖(1 / (n + 1 : ℝ)) • (w : E)‖ = 1 / (n + 1 : ℝ) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n), hw, mul_one]
      rw [hnorm, smul_smul, inv_mul_cancel₀ (hpos n).ne', one_smul]
    have hlim' : Tendsto (fun n : ℕ => F ((1 / (n + 1 : ℝ)) • (w : E))) atTop (𝓝 w) :=
      Filter.Tendsto.congr' (Eventually.of_forall fun n => (hval n).symm) tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim'
  obtain ⟨u, hu0⟩ : ∃ u : E, u ≠ 0 := exists_ne 0
  let w : Metric.sphere (0 : E) 1 :=
    ⟨‖u‖⁻¹ • u, by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]⟩
  have hwu : (w : E) ≠ 0 := by
    intro h
    have h1 : ‖(w : E)‖ = 1 := by
      rw [← dist_zero_right]
      exact w.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  let v : Metric.sphere (0 : E) 1 := ⟨-(w : E), by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_neg]
    rw [← dist_zero_right]
    exact w.2⟩
  have hvw : v ≠ w := by
    intro h
    have h' : -(w : E) = (w : E) := congrArg Subtype.val h
    have h2 : (w : E) = 0 := by
      have h3 : (w : E) + (w : E) = 0 := by
        nth_rewrite 1 [← h']
        exact neg_add_cancel _
      have h4 : (2 : ℝ) • (w : E) = 0 := by rw [two_smul]; exact h3
      exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
    exact hwu h2
  exact hvw ((key v).symm.trans (key w))

end DifferentialGeometry.Analysis
