module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

open Set Topology

namespace Metric

noncomputable def puncturedUnitBallHomeomorph (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    {p : E // p ∈ Metric.closedBall (0 : E) 1 ∧ p ≠ 0} ≃ₜ
      Metric.sphere (0 : E) 1 × Set.Ico (0 : ℝ) 1 where
  toFun p :=
    (⟨‖(p : E)‖⁻¹ • (p : E), by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.2.2)⟩,
      ⟨1 - ‖(p : E)‖, by
        have hp : ‖(p : E)‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using p.2.1
        have hp0 : 0 < ‖(p : E)‖ := norm_pos_iff.mpr p.2.2
        exact ⟨by linarith, by linarith⟩⟩)
  invFun z :=
    ⟨(1 - (z.2 : ℝ)) • (z.1 : E), by
      have hz0 : 0 ≤ 1 - (z.2 : ℝ) := by linarith [z.2.2.2]
      have hz1 : 1 - (z.2 : ℝ) ≤ 1 := by linarith [z.2.2.1]
      have hun : ‖(z.1 : E)‖ = 1 := by simp
      have hne : 1 - (z.2 : ℝ) ≠ 0 := by linarith [z.2.2.2]
      constructor
      · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
        exact hz1
      · intro h
        have hsub : (1 - (z.2 : ℝ)) • (z.1 : E) = 0 := h
        have hnorm : ‖(1 - (z.2 : ℝ)) • (z.1 : E)‖ = 1 - (z.2 : ℝ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
        rw [hsub, norm_zero] at hnorm
        exact hne hnorm.symm⟩
  left_inv p := by
    apply Subtype.ext
    change (1 - (1 - ‖(p : E)‖)) • (‖(p : E)‖⁻¹ • (p : E)) = (p : E)
    rw [show 1 - (1 - ‖(p : E)‖) = ‖(p : E)‖ by ring]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.2.2), one_smul]
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖(1 - (z.2 : ℝ)) • (z.1 : E)‖⁻¹ •
        ((1 - (z.2 : ℝ)) • (z.1 : E)) = (z.1 : E)
      have hz0 : 0 ≤ 1 - (z.2 : ℝ) := by linarith [z.2.2.2]
      have hun : ‖(z.1 : E)‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
      rw [smul_smul, inv_mul_cancel₀ (by linarith [z.2.2.2]), one_smul]
    · apply Subtype.ext
      change 1 - ‖(1 - (z.2 : ℝ)) • (z.1 : E)‖ = (z.2 : ℝ)
      have hz0 : 0 ≤ 1 - (z.2 : ℝ) := by linarith [z.2.2.2]
      have hun : ‖(z.1 : E)‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · exact Continuous.subtype_mk
        ((Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
          (fun p => norm_ne_zero_iff.mpr p.2.2)).smul continuous_subtype_val)
        (fun p => by
          rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
          change ‖(‖(p : E)‖⁻¹) • (p : E)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.2.2))
    · exact Continuous.subtype_mk
        (continuous_const.sub (continuous_norm.comp continuous_subtype_val))
        (fun p => by
          change 0 ≤ 1 - ‖(p : E)‖ ∧ 1 - ‖(p : E)‖ < 1
          have hp : ‖(p : E)‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using p.2.1
          have hp0 : 0 < ‖(p : E)‖ := norm_pos_iff.mpr p.2.2
          exact ⟨by linarith, by linarith⟩)
  continuous_invFun := by
    exact Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst))
      (fun z => by
        change (1 - (z.2 : ℝ)) • (z.1 : E) ∈ Metric.closedBall (0 : E) 1 ∧
          (1 - (z.2 : ℝ)) • (z.1 : E) ≠ 0
        have hz0 : 0 ≤ 1 - (z.2 : ℝ) := by linarith [z.2.2.2]
        have hz1 : 1 - (z.2 : ℝ) ≤ 1 := by linarith [z.2.2.1]
        have hun : ‖(z.1 : E)‖ = 1 := by simp
        have hne : 1 - (z.2 : ℝ) ≠ 0 := by linarith [z.2.2.2]
        constructor
        · rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
          exact hz1
        · intro h
          have hsub : (1 - (z.2 : ℝ)) • (z.1 : E) = 0 := h
          have hnorm : ‖(1 - (z.2 : ℝ)) • (z.1 : E)‖ = 1 - (z.2 : ℝ) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
          rw [hsub, norm_zero] at hnorm
          exact hne hnorm.symm)

theorem puncturedClosedBall_invFun_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r : ℝ} (_hr : 0 < r)
    (z : Metric.sphere (0 : E) 1 × Set.Ico (0 : ℝ) r) :
    c + (r - (z.2 : ℝ)) • (z.1 : E) ∈ Metric.closedBall c r ∧
      c + (r - (z.2 : ℝ)) • (z.1 : E) ≠ c := by
  have hz0 : 0 ≤ r - (z.2 : ℝ) := by linarith [z.2.2.2]
  have hzr : r - (z.2 : ℝ) ≤ r := by linarith [z.2.2.1, _hr]
  have hun : ‖(z.1 : E)‖ = 1 := by simp
  have hne : r - (z.2 : ℝ) ≠ 0 := by linarith [z.2.2.2]
  constructor
  · rw [Metric.mem_closedBall, dist_eq_norm]
    rw [show c + (r - (z.2 : ℝ)) • (z.1 : E) - c =
      (r - (z.2 : ℝ)) • (z.1 : E) by abel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
    exact hzr
  · intro h
    have hsub : c + (r - (z.2 : ℝ)) • (z.1 : E) - c = 0 := by rw [h, sub_self]
    rw [show c + (r - (z.2 : ℝ)) • (z.1 : E) - c =
      (r - (z.2 : ℝ)) • (z.1 : E) by abel] at hsub
    have hnorm : ‖(r - (z.2 : ℝ)) • (z.1 : E)‖ = r - (z.2 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
    rw [hsub, norm_zero] at hnorm
    exact hne hnorm.symm

noncomputable def puncturedClosedBallHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r) :
    {p : E // p ∈ Metric.closedBall c r ∧ p ≠ c} ≃ₜ
      Metric.sphere (0 : E) 1 × Set.Ico (0 : ℝ) r where
  toFun p :=
    (⟨(‖(p : E) - c‖)⁻¹ • ((p : E) - c), by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.2))⟩,
      ⟨r - ‖(p : E) - c‖, by
        have hp : ‖(p : E) - c‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using p.2.1
        have hp0 : 0 < ‖(p : E) - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr p.2.2)
        exact ⟨by linarith, by linarith⟩⟩)
  invFun z := ⟨c + (r - (z.2 : ℝ)) • (z.1 : E),
    puncturedClosedBall_invFun_mem c hr z⟩
  left_inv p := by
    apply Subtype.ext
    change c + (r - (r - ‖(p : E) - c‖)) • (‖(p : E) - c‖⁻¹ • ((p : E) - c)) =
      (p : E)
    rw [show r - (r - ‖(p : E) - c‖) = ‖(p : E) - c‖ by ring]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.2)),
      one_smul]
    abel
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [show c + (r - (z.2 : ℝ)) • (z.1 : E) - c =
        (r - (z.2 : ℝ)) • (z.1 : E) by abel]
      have hz0 : 0 ≤ r - (z.2 : ℝ) := by linarith [z.2.2.2]
      have hun : ‖(z.1 : E)‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
      rw [smul_smul, inv_mul_cancel₀ (by linarith [z.2.2.2]), one_smul]
    · apply Subtype.ext
      dsimp only
      rw [show c + (r - (z.2 : ℝ)) • (z.1 : E) - c =
        (r - (z.2 : ℝ)) • (z.1 : E) by abel]
      have hz0 : 0 ≤ r - (z.2 : ℝ) := by linarith [z.2.2.2]
      have hun : ‖(z.1 : E)‖ = 1 := by simp
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz0, hun, mul_one]
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · exact Continuous.subtype_mk
        ((Continuous.inv₀
          (continuous_norm.comp (continuous_subtype_val.sub continuous_const))
          (fun p => norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.2))).smul
            (continuous_subtype_val.sub continuous_const))
        (fun p => by
          rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
          change ‖(‖(p : E) - c‖⁻¹) • ((p : E) - c)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.2.2)))
    · exact Continuous.subtype_mk
        (continuous_const.sub
          (continuous_norm.comp (continuous_subtype_val.sub continuous_const)))
        (fun p => by
          change 0 ≤ r - ‖(p : E) - c‖ ∧ r - ‖(p : E) - c‖ < r
          have hp : ‖(p : E) - c‖ ≤ r := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using p.2.1
          have hp0 : 0 < ‖(p : E) - c‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr p.2.2)
          exact ⟨by linarith, by linarith⟩)
  continuous_invFun := by
    exact Continuous.subtype_mk
      (continuous_const.add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (continuous_subtype_val.comp continuous_fst)))
      (fun z => puncturedClosedBall_invFun_mem c hr z)

theorem puncturedClosedBallHomeomorph_fst {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r)
    (p : {p : E // p ∈ Metric.closedBall c r ∧ p ≠ c}) :
    ((puncturedClosedBallHomeomorph c hr p).1 : E) =
      ‖(p : E) - c‖⁻¹ • ((p : E) - c) := rfl

theorem puncturedClosedBallHomeomorph_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r)
    (p : {p : E // p ∈ Metric.closedBall c r ∧ p ≠ c}) :
    ((puncturedClosedBallHomeomorph c hr p).2 : ℝ) =
      r - ‖(p : E) - c‖ := rfl

theorem exists_homeomorph_closedBall_sdiff_center {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : E) {r : ℝ} (hr : 0 < r) :
    ∃ e : {p : E // p ∈ Metric.closedBall c r ∧ p ≠ c} ≃ₜ
      Metric.sphere (0 : E) 1 × Set.Ico (0 : ℝ) r,
      (∀ p, (e p).1 = (‖(p : E) - c‖)⁻¹ • ((p : E) - c)) ∧
      (∀ p, (e p).2 = r - ‖(p : E) - c‖) := by
  refine ⟨puncturedClosedBallHomeomorph c hr, ?_, ?_⟩
  · intro p
    exact puncturedClosedBallHomeomorph_fst (E := E) c hr p
  · intro p
    exact puncturedClosedBallHomeomorph_snd (E := E) c hr p

end Metric
