module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Filter Set Function
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem inner_fderiv_pos_of_sphere
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 2)} (hG : DifferentiableAt ℝ G (z, 0))
    (hsph : ∀ᶠ z' in 𝓝 z, ‖G (z', 0)‖ = 1)
    (hout : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 < ‖G (z, s)‖)
    (hsurj : Surjective (fderiv ℝ G (z, 0))) :
    0 < inner ℝ (G (z, 0)) (fderiv ℝ G (z, 0) (0, 1)) := by
  set p := G (z, 0) with hp
  set L := fderiv ℝ G (z, 0) with hL
  have hGL : HasFDerivAt G L (z, 0) := hG.hasFDerivAt
  have hp1 : ‖p‖ = 1 := hsph.self_of_nhds
  have hhor : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ p (L (v, 0)) = 0 := by
    have h1 : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin 2) => ‖G (z', 0)‖ ^ 2)
        (2 • (innerSL ℝ p).comp (L.comp (ContinuousLinearMap.inl ℝ _ ℝ))) z :=
      (hGL.comp z (hasFDerivAt_prodMk_left z (0 : ℝ))).norm_sq
    have h2 : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin 2) => ‖G (z', 0)‖ ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z := by
      apply (hasFDerivAt_const (1 : ℝ) z).congr_of_eventuallyEq
      filter_upwards [hsph] with z' hz'
      rw [hz', one_pow]
    intro v
    have h3 := congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => D v) (h1.unique h2)
    have h4 : (2 : ℕ) • inner ℝ p (L (v, 0)) = 0 := h3
    rw [two_nsmul] at h4
    linarith
  set c := inner ℝ p (L (0, 1)) with hc
  have hc0 : c ≠ 0 := by
    intro hc0
    obtain ⟨q, hq⟩ := hsurj p
    have hdec : q = (q.1, 0) + q.2 • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
      ext <;> simp
    have h1 : inner ℝ p (L q) = 0 := by
      rw [hdec, map_add, map_smul, inner_add_right, inner_smul_right, hhor q.1, ← hc, hc0,
        mul_zero, add_zero]
    rw [hq, real_inner_self_eq_norm_sq, hp1] at h1
    norm_num at h1
  have hφ : HasDerivAt (fun s : ℝ => ‖G (z, s)‖ ^ 2) (2 * c) 0 := by
    have h1 : HasFDerivAt (fun s : ℝ => ‖G (z, s)‖ ^ 2)
        (2 • (innerSL ℝ p).comp (L.comp (ContinuousLinearMap.inr ℝ _ ℝ))) 0 :=
      (hGL.comp (0 : ℝ) (hasFDerivAt_prodMk_right z (0 : ℝ))).norm_sq
    have h2 := h1.hasDerivAt
    have h3 : (2 • (innerSL ℝ p).comp (L.comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin 2)) ℝ))) (1 : ℝ) = 2 * c := by
      change (2 : ℕ) • inner ℝ p (L (0, 1)) = 2 * c
      rw [two_nsmul, ← hc]
      ring
    rwa [h3] at h2
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · exfalso
    have hT := (hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun s (hs : s ∈ Ioi (0 : ℝ)) => ne_of_gt hs))
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun s : ℝ => ‖G (z, s)‖ ^ 2) 0 s < 0 :=
      hT.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨s, hs1, hs2, hs3⟩ := (hev.and (hout.and self_mem_nhdsWithin)).exists
    rw [slope_def_field, sub_zero] at hs1
    have hs3' : (0 : ℝ) < s := hs3
    have h4 : ‖G (z, s)‖ ^ 2 - ‖G (z, 0)‖ ^ 2 < 0 := by
      by_contra hcon
      push Not at hcon
      have := div_nonneg hcon hs3'.le
      linarith
    rw [← hp, hp1] at h4
    nlinarith [norm_nonneg (G (z, s))]
  · exact hpos

end DifferentialGeometry.Analysis
