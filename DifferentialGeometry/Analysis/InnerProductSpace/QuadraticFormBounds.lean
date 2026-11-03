module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem exists_sqrt_inner_bounds
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : V →L[ℝ] V →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < b v v) :
    ∃ B D : ℝ, 0 < B ∧ 0 < D ∧
      ∀ v, B * ‖v‖ ≤ Real.sqrt (b v v) ∧ Real.sqrt (b v v) ≤ D * ‖v‖ := by
  classical
  by_cases hsub : Subsingleton V
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro v
    have hv : v = 0 := Subsingleton.eq_zero v
    subst hv
    simp
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let S : Set V := Metric.sphere (0 : V) 1
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 := by
        obtain ⟨x, y, hxy⟩ := exists_pair_ne V
        exact ⟨x - y, sub_ne_zero.mpr hxy⟩
      refine ⟨(‖v‖)⁻¹ • v, ?_⟩
      simp only [S, Metric.mem_sphere, dist_eq_norm]
      rw [sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
      field_simp [(norm_pos_iff.mpr hv).ne']
    have hcont : ContinuousOn (fun v : V => Real.sqrt (b v v)) S := by
      apply ContinuousOn.sqrt
      exact (b.continuous.clm_apply continuous_id).continuousOn
    have hScomp : IsCompact S := isCompact_sphere (0 : V) 1
    obtain ⟨vmin, hvminS, hvmin⟩ := hScomp.exists_isMinOn hSne hcont
    obtain ⟨vmax, hvmaxS, hvmax⟩ := hScomp.exists_isMaxOn hSne hcont
    let B : ℝ := Real.sqrt (b vmin vmin)
    let D : ℝ := Real.sqrt (b vmax vmax)
    have hvmin_ne : vmin ≠ 0 := by
      have h : ‖vmin‖ = 1 := by
        simpa only [S, Metric.mem_sphere, dist_eq_norm, sub_zero] using hvminS
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    have hvmax_ne : vmax ≠ 0 := by
      have h : ‖vmax‖ = 1 := by
        simpa only [S, Metric.mem_sphere, dist_eq_norm, sub_zero] using hvmaxS
      exact norm_ne_zero_iff.mp (by rw [h]; norm_num)
    have hBpos : 0 < B := Real.sqrt_pos.mpr (hpos vmin hvmin_ne)
    have hDpos : 0 < D := Real.sqrt_pos.mpr (hpos vmax hvmax_ne)
    refine ⟨B, D, hBpos, hDpos, ?_⟩
    intro v
    by_cases hv : v = 0
    · subst hv
      simp
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let c : ℝ := (‖v‖)⁻¹
      let w : V := c • v
      have hwS : w ∈ S := by
        simp only [S, Metric.mem_sphere, dist_eq_norm, w, c]
        rw [sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hvpos.le)]
        field_simp [hvpos.ne']
      have hmin := hvmin hwS
      have hmax := hvmax hwS
      change B ≤ Real.sqrt (b w w) at hmin
      change Real.sqrt (b w w) ≤ D at hmax
      have hwval : Real.sqrt (b w w) = c * Real.sqrt (b v v) := by
        have hbw : b w w = c ^ 2 * b v v := by
          simp only [w, map_smul, smul_apply, smul_eq_mul]
          ring
        rw [hbw, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (inv_nonneg.mpr hvpos.le)]
      rw [hwval] at hmin hmax
      have hmul : c * Real.sqrt (b v v) * ‖v‖ = Real.sqrt (b v v) := by
        simp only [c]
        field_simp [hvpos.ne']
      constructor
      · calc B * ‖v‖ ≤ c * Real.sqrt (b v v) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hmin (norm_nonneg v)
          _ = Real.sqrt (b v v) := hmul
      · calc Real.sqrt (b v v) = c * Real.sqrt (b v v) * ‖v‖ := hmul.symm
          _ ≤ D * ‖v‖ := mul_le_mul_of_nonneg_right hmax (norm_nonneg v)

end DifferentialGeometry.Analysis.InnerProductSpace
