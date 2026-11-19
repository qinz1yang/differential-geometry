module

public import DifferentialGeometry.Analysis.Calculus.AdjustmentStepPointwise

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Analysis

theorem adjust_step_deriv_abstract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (Q L : Submodule ℝ H) (hLQ : L ≤ Q) (a : H → H) (ψ : H → ℝ) (y x : H)
    {r Ξ E ρ a' b Lc H₀ N ν : ℝ}
    (hval : ‖a (Q.starProjection y) - (x + L.starProjection (Q.starProjection y - x))‖ ≤ Ξ * r)
    (hda : DifferentiableAt ℝ a (Q.starProjection y))
    (hder : ‖fderiv ℝ a (Q.starProjection y) - L.starProjection‖ ≤ Ξ)
    (hπ : ‖Q.starProjection y - x‖ ≤ E * ρ) (ha' : Ξ * r + E * ρ ≤ a' * ρ)
    (hψd : DifferentiableAt ℝ ψ y) (hψI : ψ y ∈ Icc (0 : ℝ) 1) (hcut : ‖fderiv ℝ ψ y‖ ≤ b / ρ)
    (hb : 0 ≤ b) (hΞ : 0 ≤ Ξ) (hL : 0 ≤ Lc) (hH : 0 ≤ H₀) (hρ : 0 < ρ) (hN : 0 ≤ N)
    (u u₀ : H) (hfirst : ‖u₀‖ ≤ Lc * N)
    (hnormal : ‖Lᗮ.starProjection (Q.starProjection u₀)‖ ≤ ν * N)
    (hprior : ‖u - u₀‖ ≤ H₀ * N) :
    DifferentiableAt ℝ (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ) y ∧
      ‖fderiv ℝ (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ) y u - u₀‖ ≤
        (a' * b * (Lc + H₀) + Ξ * (Lc + H₀) + ν + 2 * H₀) * N := by
  obtain ⟨hPd, hcomp⟩ := Submodule.norm_fderiv_starProjection_comp_sub_le Q L hda hLQ hder
  have hId : ContinuousLinearMap.id ℝ H - L.starProjection = Lᗮ.starProjection := by
    rw [L.id_eq_sum_starProjection_self_orthogonalComplement, add_sub_cancel_left]
  have hmem : Q.starProjection y ∈ Q := Submodule.starProjection_apply_mem _ _
  have hvalue : ‖(fun z => Q.starProjection (a z)) (Q.starProjection y) - Q.starProjection y‖ ≤
      a' * ρ := by
    have h1 : (fun z => Q.starProjection (a z)) (Q.starProjection y) - Q.starProjection y =
        Q.starProjection (a (Q.starProjection y) - Q.starProjection y) := by
      simp only
      rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hmem]
    rw [h1]
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    have hsplit : a (Q.starProjection y) - Q.starProjection y =
        (a (Q.starProjection y) - (x + L.starProjection (Q.starProjection y - x))) -
          Lᗮ.starProjection (Q.starProjection y - x) := by
      rw [Submodule.starProjection_orthogonal_val]
      abel
    rw [hsplit]
    have h2 : ‖Lᗮ.starProjection (Q.starProjection y - x)‖ ≤ E * ρ :=
      (Submodule.norm_starProjection_apply_le _ _).trans hπ
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ Ξ * r + E * ρ := add_le_add hval h2
      _ ≤ a' * ρ := ha'
  have hA : ‖ContinuousLinearMap.id ℝ H - L.starProjection‖ ≤ 1 := by
    rw [hId]; exact Lᗮ.starProjection_norm_le
  have hDf : (ContinuousLinearMap.id ℝ ℝ).smulRight u (1 : ℝ) = u := by simp
  have hDF : (ContinuousLinearMap.id ℝ ℝ).smulRight u₀ (1 : ℝ) = u₀ := by simp
  have hnormal' : ‖(ContinuousLinearMap.id ℝ H - L.starProjection)
      (Q.starProjection ((ContinuousLinearMap.id ℝ ℝ).smulRight u₀ (1 : ℝ)))‖ ≤ ν * N := by
    rw [hDF, hId]; exact hnormal
  have h := adjustmentMap_step_deriv Q hPd hψd L.starProjection
    ((ContinuousLinearMap.id ℝ ℝ).smulRight u) ((ContinuousLinearMap.id ℝ ℝ).smulRight u₀) 1
    hb hΞ hL hH hρ hN hψI hA hvalue hcut hcomp (by rw [hDF]; exact hfirst) hnormal'
    (by rw [hDf, hDF]; exact hprior)
  rw [hDf, hDF] at h
  exact ⟨(hasFDerivAt_adjustmentMap Q hPd hψd).differentiableAt, h⟩

end DifferentialGeometry.Analysis
