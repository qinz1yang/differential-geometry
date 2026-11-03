module

public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateLowerBound

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

def euclidBilin : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => v.1 * w.1 + v.2 * w.2)
    (fun v v' w => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun v w w' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c v w => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

theorem exists_bounded_preimage_fst (y : ℝ) :
    ∃ w : ℝ × ℝ, w.1 = y ∧ |w.1| + |w.2| ≤ 2 * ‖y‖ := by
  have hpos : ∀ v : ℝ × ℝ, v ≠ 0 → 0 < euclidBilin v v := by
    intro v hv
    simp only [euclidBilin, LinearMap.mk₂_apply]
    rcases v with ⟨a, b⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hv (by simp [h.1, h.2])
    rcases hab with ha | hb
    · have := mul_self_pos.mpr ha
      nlinarith [mul_self_nonneg b]
    · have := mul_self_pos.mpr hb
      nlinarith [mul_self_nonneg a]
  have hsurj : Function.Surjective (LinearMap.fst ℝ ℝ ℝ) := fun y => ⟨(y, 0), rfl⟩
  have hlow : ∀ v : ℝ × ℝ, (∀ k, LinearMap.fst ℝ ℝ ℝ k = 0 → euclidBilin v k = 0) →
      |v.1| + |v.2| ≤ 2 * ‖LinearMap.fst ℝ ℝ ℝ v‖ := by
    intro v hv
    have h := hv (0, 1) rfl
    simp only [euclidBilin, LinearMap.mk₂_apply, mul_zero, mul_one, zero_add] at h
    simp only [LinearMap.fst_apply, h, abs_zero, add_zero, Real.norm_eq_abs]
    linarith [abs_nonneg v.1]
  obtain ⟨w, hw, hN⟩ := exists_bounded_preimage_of_pairing_bound euclidBilin hpos
    (LinearMap.fst ℝ ℝ ℝ) hsurj (fun v => |v.1| + |v.2|) hlow y
  exact ⟨w, hw, hN⟩

theorem retained_coordinate_tilted_line :
    ∀ v ∈ Set.range (fun t : ℝ => ((t, t / 16) : ℝ × ℝ)),
      ‖v‖ ≤ 2 * 1 * ‖ContinuousLinearMap.fst ℝ ℝ ℝ v‖ := by
  let D : ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => (w, w / 16)
      map_add' := fun w w' => by ext <;> simp; ring
      map_smul' := fun r w => by ext <;> simp; ring }
  have hD : ∀ w, D w = (w, w / 16) := fun w => rfl
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]
      exact le_max_left _ _
  have hT : ∀ y : ℝ, ‖ContinuousLinearMap.inl ℝ ℝ ℝ y‖ ≤ 1 * ‖y‖ := by
    intro y
    simp [Prod.norm_def]
  have hπT : ∀ y : ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ (ContinuousLinearMap.inl ℝ ℝ ℝ y) = y :=
    fun y => rfl
  have hrough : ∀ w : ℝ,
      ‖D w - ContinuousLinearMap.inl ℝ ℝ ℝ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) w)‖ ≤ 1 / 16 * |w| := by
    intro w
    have h : D w - ContinuousLinearMap.inl ℝ ℝ ℝ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) w) =
        (0, w / 16) := by
      rw [hD, LinearMap.id_apply, ContinuousLinearMap.inl_apply, Prod.mk_sub_mk, sub_self,
        sub_zero]
    rw [h, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_div,
      max_eq_right (by positivity)]
    norm_num
    linarith [abs_nonneg w]
  have hpre : ∀ v ∈ Set.range (fun t : ℝ => ((t, t / 16) : ℝ × ℝ)),
      ∃ w, ‖D w - v‖ ≤ 2 * (1 / 16) * ‖v‖ ∧ |w| ≤ 2 * ‖v‖ := by
    rintro v ⟨t, rfl⟩
    refine ⟨t, ?_, ?_⟩
    · rw [hD, sub_self, norm_zero]
      positivity
    · have h1 : |t| ≤ ‖((t, t / 16) : ℝ × ℝ)‖ := by
        rw [Prod.norm_def, ← Real.norm_eq_abs]
        exact le_max_left _ _
      linarith [abs_nonneg t]
  exact retained_coordinate_lower_bound_of_pp (fun w : ℝ => |w|)
    (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst
    (ContinuousLinearMap.inl ℝ ℝ ℝ) hπT hT D LinearMap.id hrough _ hpre le_rfl (by norm_num)
    (by norm_num)

end DifferentialGeometry.Analysis
