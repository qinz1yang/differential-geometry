module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import DifferentialGeometry.Analysis.FiniteDimensional.Coercivity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric NormedSpace
namespace DifferentialGeometry.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_pos_forall_norm_sq_le_quadratic
    [NeZero (Module.finrank ℝ E)]
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ c : ℝ, 0 < c ∧ (∀ x, c * ‖x‖ ^ 2 ≤ B x x) ∧
      ∀ d : ℝ, (∀ x, d * ‖x‖ ^ 2 ≤ B x x) → d ≤ c := by
  classical
  let : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  set Q : E → ℝ := fun x => B x x with hQ
  have hQcont : Continuous Q := B.continuous.clm_apply continuous_id
  have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hQpos : ∀ x ∈ Metric.sphere (0 : E) 1, (0 : ℝ) < Q x := by
    intro x hx
    have hxne : x ≠ 0 := by
      intro h
      rw [h] at hx
      simp only [mem_sphere_zero_iff_norm, norm_zero] at hx
      exact zero_ne_one hx
    exact hpos x hxne
  obtain ⟨u₀, hu₀_sphere, hu₀_min⟩ :=
    hsphere.exists_isMinOn hsphere_ne hQcont.continuousOn
  set c : ℝ := Q u₀ with hc_def
  have hc_pos : 0 < c := by
    rw [hc_def]
    exact hQpos u₀ hu₀_sphere
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro x
    rcases eq_or_ne x 0 with hx0 | hx0
    · subst x
      rw [ContinuousLinearMap.map_zero₂, norm_zero]
      simp
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      set u : E := ‖x‖⁻¹ • x with hu_def
      have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, hu_def, norm_smul]
        simp only [norm_inv, Real.norm_eq_abs, abs_of_pos hnx_pos]
        exact inv_mul_cancel₀ (ne_of_gt hnx_pos)
      have hcuQ : Q u₀ ≤ Q u := hu₀_min hu_sphere
      have hcu : c ≤ B u u := by
        simpa only [hc_def, hQ] using hcuQ
      have hx_eq : x = ‖x‖ • u := by
        rw [hu_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hnx_pos), one_smul]
      have hQscale : B x x = ‖x‖ ^ 2 * B u u := by
        nth_rewrite 1 [hx_eq]
        nth_rewrite 2 [hx_eq]
        rw [ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_smul,
          smul_eq_mul, smul_eq_mul]
        ring
      rw [hQscale]
      calc
        c * ‖x‖ ^ 2 = ‖x‖ ^ 2 * c := by ring
        _ ≤ ‖x‖ ^ 2 * B u u := mul_le_mul_of_nonneg_left hcu (sq_nonneg _)
  · intro d hd
    have hu₀_norm : ‖u₀‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using hu₀_sphere
    have hdu₀ : d ≤ B u₀ u₀ := by
      have hdu := hd u₀
      rw [hu₀_norm, one_pow, mul_one] at hdu
      exact hdu
    simpa only [hc_def, hQ] using hdu₀

theorem exists_pos_radius_pos_diagonal (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v : E, v ≠ 0 → 0 < B v v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : E →L[ℝ] E →L[ℝ] ℝ, ‖A - B‖ < δ →
      ∀ v : E, v ≠ 0 → 0 < A v v := by
  obtain ⟨c, hc, hcoerc⟩ := ContinuousLinearMap.isCoercive_of_posDef B hB
  refine ⟨c, hc, fun A hA v hv => ?_⟩
  have herr : |A v v - B v v| ≤ ‖A - B‖ * ‖v‖ * ‖v‖ := by
    simpa only [sub_apply, Real.norm_eq_abs] using
      (A - B).le_opNorm₂ v v
  have hstrict : ‖A - B‖ * ‖v‖ * ‖v‖ < c * ‖v‖ * ‖v‖ :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hA (norm_pos_iff.mpr hv))
      (norm_pos_iff.mpr hv)
  have habs := (abs_le.mp herr).1
  linarith [hcoerc v]

theorem isOpen_pos_diagonal :
    IsOpen {B : E →L[ℝ] E →L[ℝ] ℝ | ∀ v : E, v ≠ 0 → 0 < B v v} := by
  apply (Metric.isOpen_iff (α := E →L[ℝ] E →L[ℝ] ℝ)).mpr
  intro B hB
  obtain ⟨δ, hδ, hball⟩ := exists_pos_radius_pos_diagonal B hB
  refine ⟨δ, hδ, fun A hA => ?_⟩
  apply hball A
  change dist A B < δ at hA
  rw [dist_eq_norm A B] at hA
  exact hA

end DifferentialGeometry.Analysis
