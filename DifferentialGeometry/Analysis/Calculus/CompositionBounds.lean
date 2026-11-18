module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_comp_sub_comp_le (A B : F →L[ℝ] G) (U V : E →L[ℝ] F) :
    ‖A.comp U - B.comp V‖ ≤ ‖A‖ * ‖U - V‖ + ‖A - B‖ * ‖V‖ := by
  have heq : A.comp U - B.comp V = A.comp (U - V) + (A - B).comp V := by
    ext x
    simp only [sub_apply, add_apply, comp_apply, map_sub]
    abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))

end ContinuousLinearMap

namespace DifferentialGeometry.Analysis

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_fderiv_comp_sub_le {W : F → G} {U V : E → F} {x : E}
    (hW : Differentiable ℝ W) (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    {A B L ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hDW : ‖fderiv ℝ W (U x)‖ ≤ A)
    (hLip : ‖fderiv ℝ W (U x) - fderiv ℝ W (V x)‖ ≤ B * ‖U x - V x‖)
    (hvalue : ‖U x - V x‖ ≤ ε)
    (hderiv : ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ ε)
    (hDV : ‖fderiv ℝ V x‖ ≤ L) :
    ‖fderiv ℝ (W ∘ U) x - fderiv ℝ (W ∘ V) x‖ ≤ (A + B * L) * ε := by
  rw [fderiv_comp x (hW (U x)) hU, fderiv_comp x (hW (V x)) hV]
  apply (ContinuousLinearMap.norm_comp_sub_comp_le _ _ _ _).trans
  have h1 := mul_le_mul hDW hderiv (norm_nonneg _) hA
  have h2 := mul_le_mul hLip hDV (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvalue hB) hL
  nlinarith

theorem c1_comp_sub_le_of_derivative_bounds {W : F → G} {U V : E → F} {x : E}
    (hW : Differentiable ℝ W) (hDW : Differentiable ℝ (fderiv ℝ W))
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    {A B L ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hfirst : ∀ y, ‖fderiv ℝ W y‖ ≤ A)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B)
    (hvalue : ‖U x - V x‖ ≤ ε)
    (hderiv : ‖fderiv ℝ U x - fderiv ℝ V x‖ ≤ ε)
    (hDV : ‖fderiv ℝ V x‖ ≤ L) :
    max ‖W (U x) - W (V x)‖
      ‖fderiv ℝ (W ∘ U) x - fderiv ℝ (W ∘ V) x‖ ≤ (A + B * L) * ε := by
  have hv := (convex_univ : Convex ℝ (Set.univ : Set F)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hW y) (fun y _ => hfirst y) (Set.mem_univ (V x)) (Set.mem_univ (U x))
  have hd := (convex_univ : Convex ℝ (Set.univ : Set F)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hDW y) (fun y _ => hsecond y) (Set.mem_univ (V x)) (Set.mem_univ (U x))
  apply max_le
  · have h := hv.trans (mul_le_mul_of_nonneg_left hvalue hA)
    nlinarith [mul_nonneg (mul_nonneg hB hL) hε]
  · exact norm_fderiv_comp_sub_le hW hU hV hA hB hL (hfirst _) hd hvalue hderiv hDV

theorem norm_sub_and_fderiv_sub_le_of_c2 {F' G : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : F' → G} (hW : ContDiff ℝ 2 W) {A₁ A₂ ε L ν : ℝ}
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ A₁) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ A₂)
    (y₁ y₂ d₁ d₂ : F') (hy : ‖y₁ - y₂‖ ≤ ε) (hd : ‖d₁ - d₂‖ ≤ ε * ν) (hd₂ : ‖d₂‖ ≤ L * ν) :
    ‖W y₁ - W y₂‖ ≤ A₁ * ε ∧
      ‖fderiv ℝ W y₁ d₁ - fderiv ℝ W y₂ d₂‖ ≤ (A₁ + A₂ * L) * ε * ν := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hDW : Differentiable ℝ (fderiv ℝ W) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  have hA₁ : 0 ≤ A₁ := (norm_nonneg _).trans (h1 y₁)
  have hA₂ : 0 ≤ A₂ := (norm_nonneg _).trans (h2 y₁)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hy
  have hval : ‖W y₁ - W y₂‖ ≤ A₁ * ε := by
    let Uc : ℝ → F' := fun _ => y₁
    let Vc : ℝ → F' := fun _ => y₂
    have hUcdiff : DifferentiableAt ℝ Uc 0 := differentiableAt_const y₁
    have hVcdiff : DifferentiableAt ℝ Vc 0 := differentiableAt_const y₂
    have hUc : fderiv ℝ Uc 0 = 0 := fderiv_const_apply y₁
    have hVc : fderiv ℝ Vc 0 = 0 := fderiv_const_apply y₂
    have hmain := c1_comp_sub_le_of_derivative_bounds
      (W := W) (U := Uc) (V := Vc) (x := 0) hWd hDW hUcdiff hVcdiff
      hA₁ hA₂ (by norm_num : (0 : ℝ) ≤ 0) hε h1 h2
      (by simpa [Uc, Vc] using hy)
      (by rw [hUc, hVc, sub_self, norm_zero]; exact hε)
      (by rw [hVc, norm_zero])
    have hmax := (le_max_left _ _).trans hmain
    simpa [Uc, Vc] using hmax
  constructor
  · exact hval
  · by_cases hε0 : ε = 0
    · have hy0 : y₁ = y₂ := by
        have h : ‖y₁ - y₂‖ = 0 := le_antisymm (by simpa [hε0] using hy) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h)
      have hd0 : d₁ = d₂ := by
        have h : ‖d₁ - d₂‖ = 0 := le_antisymm (by simpa [hε0] using hd) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h)
      subst y₂
      subst d₂
      simp [hε0]
    · have hεpos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
      by_cases hν0 : ν = 0
      · have hd0 : d₁ = d₂ := by
          have h : ‖d₁ - d₂‖ = 0 := le_antisymm (by simpa [hν0] using hd) (norm_nonneg _)
          exact sub_eq_zero.mp (norm_eq_zero.mp h)
        have hd20 : d₂ = 0 := by
          have h : ‖d₂‖ = 0 := le_antisymm (by simpa [hν0] using hd₂) (norm_nonneg _)
          exact norm_eq_zero.mp h
        subst d₂
        subst d₁
        simp [hν0]
      · have hν : 0 ≤ ν := by
          have h : 0 ≤ ε * ν := (norm_nonneg (d₁ - d₂)).trans hd
          nlinarith
        have hνpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm hν0)
        let U : ℝ → F' := fun t => y₁ + t • (ν⁻¹ • d₁)
        let V : ℝ → F' := fun t => y₂ + t • (ν⁻¹ • d₂)
        have hU : fderiv ℝ U 0 =
            ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • d₁) := by
          rw [show U = fun t : ℝ => y₁ + t • (ν⁻¹ • d₁) by rfl]
          rw [fderiv_const_add, fderiv_smul_const differentiableAt_id,
            show (fun t : ℝ => t) = id by rfl, fderiv_id]
        have hV : fderiv ℝ V 0 =
            ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • d₂) := by
          rw [show V = fun t : ℝ => y₂ + t • (ν⁻¹ • d₂) by rfl]
          rw [fderiv_const_add, fderiv_smul_const differentiableAt_id,
            show (fun t : ℝ => t) = id by rfl, fderiv_id]
        have hUdiff : DifferentiableAt ℝ U 0 := by
          rw [show U = fun t : ℝ => y₁ + t • (ν⁻¹ • d₁) by rfl]
          fun_prop
        have hVdiff : DifferentiableAt ℝ V 0 := by
          rw [show V = fun t : ℝ => y₂ + t • (ν⁻¹ • d₂) by rfl]
          fun_prop
        have hvalue : ‖U 0 - V 0‖ ≤ ε := by
          simpa [U, V] using hy
        have hderiv : ‖fderiv ℝ U 0 - fderiv ℝ V 0‖ ≤ ε := by
          rw [hU, hV, show
            ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • d₁) -
                ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • d₂) =
              ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • (d₁ - d₂)) by
            ext
            simp only [sub_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.id_apply, one_smul, smul_sub]]
          calc
            ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • (d₁ - d₂))‖ =
                ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖ν⁻¹ • (d₁ - d₂)‖ :=
              ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ 1 * ‖ν⁻¹ • (d₁ - d₂)‖ :=
              mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)
            _ = ‖ν⁻¹ • (d₁ - d₂)‖ := one_mul _
            _ = ‖ν⁻¹‖ * ‖d₁ - d₂‖ := norm_smul _ _
            _ = ν⁻¹ * ‖d₁ - d₂‖ := by
              rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hνpos)]
            _ ≤ ν⁻¹ * (ε * ν) :=
              mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hνpos.le)
            _ = ε := by field_simp [ne_of_gt hνpos]
        have hDV : ‖fderiv ℝ V 0‖ ≤ L := by
          rw [hV]
          calc
            ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ν⁻¹ • d₂)‖ =
                ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖ν⁻¹ • d₂‖ :=
              ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ 1 * ‖ν⁻¹ • d₂‖ :=
              mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)
            _ = ‖ν⁻¹ • d₂‖ := one_mul _
            _ = ‖ν⁻¹‖ * ‖d₂‖ := norm_smul _ _
            _ = ν⁻¹ * ‖d₂‖ := by
              rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hνpos)]
            _ ≤ ν⁻¹ * (L * ν) :=
              mul_le_mul_of_nonneg_left hd₂ (inv_nonneg.mpr hνpos.le)
            _ = L := by field_simp [ne_of_gt hνpos]
        have hL : 0 ≤ L := (norm_nonneg _).trans hDV
        have hmain := c1_comp_sub_le_of_derivative_bounds
          (W := W) (U := U) (V := V) (x := 0) hWd hDW hUdiff hVdiff
          hA₁ hA₂ hL hε h1 h2 hvalue hderiv hDV
        have hcomp : ‖fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0‖ ≤
            (A₁ + A₂ * L) * ε :=
          (le_max_right _ _).trans hmain
        have happly : (fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0) ν =
            fderiv ℝ W y₁ d₁ - fderiv ℝ W y₂ d₂ := by
          rw [sub_apply, fderiv_comp 0 (hWd (U 0)) hUdiff,
            fderiv_comp 0 (hWd (V 0)) hVdiff, hU, hV]
          simp only [U, V, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul]
          rw [mul_inv_cancel₀ (ne_of_gt hνpos)]
          simp only [zero_mul, zero_smul, add_zero, one_smul]
        rw [← happly]
        have hle := ContinuousLinearMap.le_opNorm
          (fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0) ν
        simp only [Real.norm_eq_abs, abs_of_nonneg hν] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right hcomp hν)

end DifferentialGeometry.Analysis
