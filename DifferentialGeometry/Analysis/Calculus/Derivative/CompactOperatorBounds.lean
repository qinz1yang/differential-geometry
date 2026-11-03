module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

noncomputable section

open Set

namespace ContDiffOn

theorem exists_norm_fderiv_apply_sub_le_of_isCompact {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : V → W} {U K : Set V} (hF : ContDiffOn ℝ 2 F U)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ p q : V,
        ‖fderiv ℝ F x p - fderiv ℝ F y q‖ ≤
          A * ‖p - q‖ + B * ‖x - y‖ * ‖q‖ := by
  have hDF : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have hlocal : LocallyLipschitzOn K (fderiv ℝ F) := by
    intro x hx
    obtain ⟨B, s, hs, hB⟩ := (hDF.contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨B, s, mem_nhdsWithin_of_mem_nhds hs, hB⟩
  obtain ⟨B, hB⟩ := hlocal.exists_lipschitzOnWith_of_compact hK
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hDF.continuousOn.mono hKU)
  refine ⟨max A 0, B, le_max_right _ _, B.coe_nonneg, ?_⟩
  intro x hx y hy p q
  have hAx : ‖fderiv ℝ F x‖ ≤ max A 0 := (hA x hx).trans (le_max_left _ _)
  have hBxy : ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ B * ‖x - y‖ :=
    hB.norm_sub_le hx hy
  calc
    ‖fderiv ℝ F x p - fderiv ℝ F y q‖ =
      ‖fderiv ℝ F x (p - q) + (fderiv ℝ F x - fderiv ℝ F y) q‖ := by
        congr 1
        simp only [map_sub, sub_apply]
        abel
    _ ≤ ‖fderiv ℝ F x (p - q)‖ + ‖(fderiv ℝ F x - fderiv ℝ F y) q‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ F x‖ * ‖p - q‖ + ‖fderiv ℝ F x - fderiv ℝ F y‖ * ‖q‖ :=
      add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ max A 0 * ‖p - q‖ + B * ‖x - y‖ * ‖q‖ := by gcongr

end ContDiffOn
