module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

noncomputable section

open scoped ContDiff Topology
open Asymptotics Set

namespace DifferentialGeometry
namespace Analysis

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem jointDerivWithin
    {G : ℝ → E → F} {R : ℝ × E → F} {W : E →L[ℝ] F}
    {a b : ℝ} {V : Set E} {p₀ : ℝ × E}
    (hp₀ : p₀ ∈ Set.Icc a b ×ˢ V)
    (hpde : ∀ p ∈ Set.Icc a b ×ˢ V,
      HasDerivWithinAt (fun s : ℝ => G s p.2) (R p) (Set.Icc a b) p.1)
    (hRc : ContinuousWithinAt R (Set.Icc a b ×ˢ V) p₀)
    (hslice : HasFDerivAt (fun y : E => G p₀.1 y) W p₀.2) :
    HasFDerivWithinAt (fun p : ℝ × E => G p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p₀)
        + W.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (Set.Icc a b ×ˢ V) p₀ := by
  have h₁ : HasFDerivWithinAt (fun p : ℝ × E => G p₀.1 p.2)
      (W.comp (ContinuousLinearMap.snd ℝ ℝ E))
      (Set.Icc a b ×ˢ V) p₀ :=
    (hslice.comp p₀ hasFDerivAt_snd).hasFDerivWithinAt
  have h₂ : HasFDerivWithinAt (fun p : ℝ × E => G p.1 p.2 - G p₀.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p₀))
      (Set.Icc a b ×ˢ V) p₀ := by
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hev : ∀ᶠ q in nhdsWithin p₀ (Set.Icc a b ×ˢ V),
        ‖R q - R p₀‖ ≤ ε := by
      filter_upwards [hRc (Metric.closedBall_mem_nhds (R p₀) hε)] with q hq
      change dist (R q) (R p₀) ≤ ε at hq
      simpa only [dist_eq_norm] using hq
    have hmem : {q : ℝ × E | ‖R q - R p₀‖ ≤ ε} ∈
        nhdsWithin p₀ (Set.Icc a b ×ˢ V) := hev
    obtain ⟨r, hr0, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    have hnear : Metric.ball p₀ r ∩ (Set.Icc a b ×ˢ V) ∈
        nhdsWithin p₀ (Set.Icc a b ×ˢ V) :=
      Metric.mem_nhdsWithin_iff.mpr ⟨r, hr0, Set.Subset.rfl⟩
    filter_upwards [hnear] with p hp
    have hseg : ∀ s ∈ uIcc p₀.1 p.1,
        (s, p.2) ∈ Metric.ball p₀ r ∩ (Set.Icc a b ×ˢ V) := by
      intro s hs
      have h1 : |s - p₀.1| ≤ |p.1 - p₀.1| := abs_sub_left_of_mem_uIcc hs
      have h2 : dist (s, p.2) p₀ ≤ dist p p₀ := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact max_le_max (by simpa only [Real.dist_eq] using h1) le_rfl
      refine ⟨lt_of_le_of_lt h2 hp.1, ?_⟩
      exact ⟨Set.uIcc_subset_Icc hp₀.1 hp.2.1 hs, hp.2.2⟩
    have hder : ∀ s ∈ uIcc p₀.1 p.1,
        HasDerivWithinAt (fun s' : ℝ => G s' p.2 - (s' - p₀.1) • R p₀)
          (R (s, p.2) - R p₀) (uIcc p₀.1 p.1) s := by
      intro s hs
      have hd := hpde (s, p.2) (hseg s hs).2
      have hlin : HasDerivAt (fun s' : ℝ => (s' - p₀.1) • R p₀) (R p₀) s := by
        simpa using ((hasDerivAt_id s).sub_const p₀.1).smul_const (R p₀)
      exact (hd.sub hlin.hasDerivWithinAt).mono
        (Set.uIcc_subset_Icc hp₀.1 hp.2.1)
    have hbound : ∀ s ∈ uIcc p₀.1 p.1, ‖R (s, p.2) - R p₀‖ ≤ ε :=
      fun s hs => hball (hseg s hs)
    have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      (convex_uIcc p₀.1 p.1) left_mem_uIcc right_mem_uIcc
    calc
      ‖(fun p : ℝ × E => G p.1 p.2 - G p₀.1 p.2) p
          - (fun p : ℝ × E => G p.1 p.2 - G p₀.1 p.2) p₀
          - ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p₀)) (p - p₀)‖ =
          ‖(G p.1 p.2 - (p.1 - p₀.1) • R p₀)
            - (G p₀.1 p.2 - (p₀.1 - p₀.1) • R p₀)‖ := by
        simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
          Prod.fst_sub, sub_self, zero_smul, sub_zero]
        congr 1
        abel
      _ ≤ ε * ‖p.1 - p₀.1‖ := hMVT
      _ ≤ ε * ‖p - p₀‖ := by
        have : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := by
          simpa only [Prod.fst_sub] using norm_fst_le (p - p₀)
        exact mul_le_mul_of_nonneg_left this hε.le
  have h₃ := h₂.add h₁
  refine h₃.congr' ?_ hp₀
  intro p _
  exact (sub_add_cancel _ _).symm

theorem hasFDerivAt_of_slice {G : ℝ → E → F} {R : ℝ × E → F} {W : E →L[ℝ] F}
    {U : Set (ℝ × E)} (hU : IsOpen U) {p₀ : ℝ × E} (hp₀ : p₀ ∈ U)
    (hpde : ∀ p ∈ U, HasDerivAt (fun s : ℝ => G s p.2) (R p) p.1)
    (hRc : ContinuousWithinAt R U p₀)
    (hslice : HasFDerivAt (fun y : E => G p₀.1 y) W p₀.2) :
    HasFDerivAt (fun p : ℝ × E => G p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p₀)
        + W.comp (ContinuousLinearMap.snd ℝ ℝ E)) p₀ := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU p₀ hp₀
  let a : ℝ := p₀.1 - ρ / 2
  let b : ℝ := p₀.1 + ρ / 2
  let V : Set E := Metric.closedBall p₀.2 (ρ / 2)
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have ha : a < p₀.1 := by dsimp [a]; linarith
  have hb : p₀.1 < b := by dsimp [b]; linarith
  have hV : p₀.2 ∈ V := by dsimp [V]; exact Metric.mem_closedBall_self hρ2.le
  have hp₀box : p₀ ∈ Set.Icc a b ×ˢ V := ⟨⟨ha.le, hb.le⟩, hV⟩
  have hboxU : Set.Icc a b ×ˢ V ⊆ U := by
    intro q hq
    apply hρU
    rw [Metric.mem_ball, Prod.dist_eq]
    have hqa : p₀.1 - ρ / 2 ≤ q.1 := by simpa [a] using hq.1.1
    have hqb : q.1 ≤ p₀.1 + ρ / 2 := by simpa [b] using hq.1.2
    have hq1 : dist q.1 p₀.1 ≤ ρ / 2 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    have hq2 : dist q.2 p₀.2 ≤ ρ / 2 := by simpa [V] using hq.2
    exact max_lt (lt_of_le_of_lt hq1 (half_lt_self hρ))
      (lt_of_le_of_lt hq2 (half_lt_self hρ))
  have hpde' : ∀ q ∈ Set.Icc a b ×ˢ V,
      HasDerivWithinAt (fun s : ℝ => G s q.2) (R q) (Set.Icc a b) q.1 :=
    fun q hq => (hpde q (hboxU hq)).hasDerivWithinAt
  have hwithin := jointDerivWithin hp₀box hpde' (hRc.mono hboxU) hslice
  have hnhds : Set.Icc a b ×ˢ V ∈ 𝓝 p₀ :=
    prod_mem_nhds (Icc_mem_nhds ha hb) (by simpa [V] using Metric.closedBall_mem_nhds p₀.2 hρ2)
  exact hwithin.hasFDerivAt hnhds

theorem contDiffOn_succ_of_pde {q : ℕ}
    {G : ℝ → E → F} {R : ℝ × E → F} {W : ℝ × E → E →L[ℝ] F} {U : Set (ℝ × E)}
    (hU : IsOpen U)
    (hpde : ∀ p ∈ U, HasDerivAt (fun s : ℝ => G s p.2) (R p) p.1)
    (hslice : ∀ p ∈ U, HasFDerivAt (fun y : E => G p.1 y) (W p) p.2)
    (hR : ContDiffOn ℝ q R U) (hW : ContDiffOn ℝ q W U) :
    ContDiffOn ℝ (q + 1) (fun p : ℝ × E => G p.1 p.2) U := by
  have hL : ∀ p ∈ U, HasFDerivAt (fun p : ℝ × E => G p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p)
        + (W p).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := fun p hp =>
    hasFDerivAt_of_slice hU hp hpde (hR.continuousOn.continuousWithinAt hp) (hslice p hp)
  have hdiff : DifferentiableOn ℝ (fun p : ℝ × E => G p.1 p.2) U := fun p hp =>
    ((hL p hp).differentiableAt).differentiableWithinAt
  have hfderiv : ContDiffOn ℝ q (fderiv ℝ (fun p : ℝ × E => G p.1 p.2)) U := by
    have hpart1 : ContDiffOn ℝ q (fun p : ℝ × E =>
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p)) U := by
      have hclm : ContDiff ℝ q (fun c : F =>
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight c) :=
        (ContinuousLinearMap.smulRightL ℝ (ℝ × E) F
          (ContinuousLinearMap.fst ℝ ℝ E)).contDiff
      exact hclm.comp_contDiffOn hR
    have hpart2 : ContDiffOn ℝ q (fun p : ℝ × E =>
        (W p).comp (ContinuousLinearMap.snd ℝ ℝ E)) U :=
      hW.clm_comp contDiffOn_const
    exact (hpart1.add hpart2).congr fun p hp => (hL p hp).fderiv
  exact (contDiffOn_succ_iff_fderiv_of_isOpen hU).2
    ⟨hdiff, by simp, hfderiv⟩

theorem contDiffOn_one_of_pde
    {G : ℝ → E → F} {R : ℝ × E → F} {W : ℝ × E → E →L[ℝ] F} {U : Set (ℝ × E)}
    (hU : IsOpen U)
    (hpde : ∀ p ∈ U, HasDerivAt (fun s : ℝ => G s p.2) (R p) p.1)
    (hslice : ∀ p ∈ U, HasFDerivAt (fun y : E => G p.1 y) (W p) p.2)
    (hR : ContinuousOn R U) (hW : ContinuousOn W U) :
    ContDiffOn ℝ 1 (fun p : ℝ × E => G p.1 p.2) U := by
  have h := contDiffOn_succ_of_pde (q := 0) hU hpde hslice
    (contDiffOn_zero.2 hR) (contDiffOn_zero.2 hW)
  simpa using h

theorem contDiffIcc_succ {q : ℕ}
    {G : ℝ → E → F} {R : ℝ × E → F} {W : ℝ × E → E →L[ℝ] F}
    {a b : ℝ} {V : Set E}
    (hab : a < b) (hV : IsOpen V)
    (hpde : ∀ p ∈ Set.Icc a b ×ˢ V,
      HasDerivWithinAt (fun s : ℝ => G s p.2) (R p) (Set.Icc a b) p.1)
    (hslice : ∀ p ∈ Set.Icc a b ×ˢ V,
      HasFDerivAt (fun y : E => G p.1 y) (W p) p.2)
    (hR : ContDiffOn ℝ q R (Set.Icc a b ×ˢ V))
    (hW : ContDiffOn ℝ q W (Set.Icc a b ×ˢ V)) :
    ContDiffOn ℝ (q + 1) (fun p : ℝ × E => G p.1 p.2)
      (Set.Icc a b ×ˢ V) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc a b ×ˢ V) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hab) hV.uniqueDiffOn
  rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn huniq]
  refine ⟨by simp, ?_⟩
  refine ⟨fun p =>
    (ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p)
      + (W p).comp (ContinuousLinearMap.snd ℝ ℝ E), ?_, ?_⟩
  · have hpart1 : ContDiffOn ℝ q (fun p : ℝ × E =>
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (R p))
        (Set.Icc a b ×ˢ V) := by
      have hclm : ContDiff ℝ q (fun c : F =>
          (ContinuousLinearMap.fst ℝ ℝ E).smulRight c) :=
        (ContinuousLinearMap.smulRightL ℝ (ℝ × E) F
          (ContinuousLinearMap.fst ℝ ℝ E)).contDiff
      exact hclm.comp_contDiffOn hR
    have hpart2 : ContDiffOn ℝ q (fun p : ℝ × E =>
        (W p).comp (ContinuousLinearMap.snd ℝ ℝ E))
        (Set.Icc a b ×ˢ V) :=
      hW.clm_comp contDiffOn_const
    exact hpart1.add hpart2
  · intro p hp
    exact jointDerivWithin hp hpde
      (hR.continuousOn.continuousWithinAt hp) (hslice p hp)

theorem contDiffOn_inf_of_pde
    {G : ℝ → E → F} {R : ℝ × E → F} {W : ℝ × E → E →L[ℝ] F} {U : Set (ℝ × E)}
    (hU : IsOpen U)
    (hpde : ∀ p ∈ U, HasDerivAt (fun s : ℝ => G s p.2) (R p) p.1)
    (hslice : ∀ p ∈ U, HasFDerivAt (fun y : E => G p.1 y) (W p) p.2)
    (hR : ContDiffOn ℝ ∞ R U) (hW : ContDiffOn ℝ ∞ W U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => G p.1 p.2) U := by
  rw [contDiffOn_infty]
  intro n
  cases n with
  | zero =>
    exact (contDiffOn_one_of_pde hU hpde hslice hR.continuousOn hW.continuousOn).of_le
      (by exact_mod_cast Nat.zero_le (n := 1))
  | succ q =>
    have h := contDiffOn_succ_of_pde (q := q) hU hpde hslice
      (hR.of_le (mod_cast le_top)) (hW.of_le (mod_cast le_top))
    exact_mod_cast h

end Analysis
end DifferentialGeometry
