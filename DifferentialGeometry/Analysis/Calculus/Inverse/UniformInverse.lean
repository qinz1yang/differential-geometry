module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Topology.Compactness.UniformBounds
public import DifferentialGeometry.Analysis.Calculus.Inverse.ParameterizedInverse
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric

@[expose] public section

noncomputable section
open Set

namespace DifferentialGeometry.Analysis

theorem exists_uniform_unique_root_of_pos_deriv
    {P : Type*} [TopologicalSpace P] {K : Set P} (hK : IsCompact K)
    {h dh : P → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ContinuousOn (fun z : P × ℝ ↦ dh z.1 z.2) (K ×ˢ Icc 0 ρ))
    (hderiv : ∀ p ∈ K, ∀ r ∈ Icc 0 ρ, HasDerivWithinAt (h p) (dh p r) (Icc 0 ρ) r)
    (hzero : ∀ p ∈ K, h p 0 = 0) (hpos : ∀ p ∈ K, 0 < dh p 0) :
    ∃ ε > 0, ε ≤ ρ ∧ ∃ m > 0, ∀ p ∈ K,
      StrictMonoOn (h p) (Icc 0 ε) ∧
      (∀ r ∈ Icc 0 ε, m * r ≤ h p r) ∧
      ∀ s ∈ Icc 0 (m * ε), ∃! r : ℝ, r ∈ Icc 0 ε ∧ h p r = s := by
  obtain ⟨ε, hε, hερ, m, hm, hb⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound_on_Icc hK hρ hd hpos
  refine ⟨ε, hε, hερ, m, hm, ?_⟩
  intro p hp
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 ρ := Icc_subset_Icc_right hερ
  have hc : ContinuousOn (h p) (Icc 0 ε) := by
    intro r hr
    exact (hderiv p hp r (hsub hr)).continuousWithinAt.mono hsub
  have hda : ∀ r ∈ interior (Icc (0 : ℝ) ε), HasDerivAt (h p) (dh p r) r := by
    intro r hr
    rw [interior_Icc] at hr
    exact (hderiv p hp r (hsub ⟨hr.1.le, hr.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le hερ))
  have hd' : DifferentiableOn ℝ (h p) (interior (Icc (0 : ℝ) ε)) :=
    fun r hr ↦ (hda r hr).differentiableAt.differentiableWithinAt
  have hge : ∀ r ∈ interior (Icc (0 : ℝ) ε), m ≤ deriv (h p) r := by
    intro r hr
    rw [(hda r hr).deriv]
    exact hb p hp r (interior_subset hr)
  have hgrowth := (convex_Icc (0 : ℝ) ε).mul_sub_le_image_sub_of_le_deriv hc hd' hge
  have hmono : StrictMonoOn (h p) (Icc 0 ε) := by
    intro x hx y hy hxy
    have h := hgrowth x hx y hy hxy.le
    have hpositive : 0 < m * (y - x) := mul_pos hm (sub_pos.mpr hxy)
    linarith
  have hbound : ∀ r ∈ Icc 0 ε, m * r ≤ h p r := by
    intro r hr
    have h := hgrowth 0 ⟨le_rfl, hε.le⟩ r hr hr.1
    simpa only [hzero p hp, sub_zero] using h
  refine ⟨hmono, hbound, ?_⟩
  intro s hs
  have hs' : s ∈ Icc (h p 0) (h p ε) :=
    ⟨by simpa only [hzero p hp] using hs.1,
      hs.2.trans (hbound ε ⟨hε.le, le_rfl⟩)⟩
  obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc hε.le hc hs'
  refine ⟨r, ⟨hr, hrs⟩, ?_⟩
  intro r' hr'
  exact hmono.injOn hr'.1 hr (hr'.2.trans hrs.symm)

private theorem continuousOn_inverse_of_compact
    {P : Type*} [TopologicalSpace P] [T2Space P]
    {K : Set P} {J T : Set ℝ} (hK : IsCompact K) (hJ : IsCompact J)
    {h : P × ℝ → ℝ} {R : P × ℝ → ℝ}
    (hh : ContinuousOn h (K ×ˢ J))
    (hinj : ∀ p ∈ K, InjOn (fun r ↦ h (p, r)) J)
    (hR : ∀ q ∈ K ×ˢ T, R q ∈ J ∧ h (q.1, R q) = q.2) :
    ContinuousOn R (K ×ˢ T) := by
  let D := K ×ˢ J
  let S := K ×ˢ T
  let : CompactSpace D := isCompact_iff_compactSpace.mp (hK.prod hJ)
  let F : D → P × ℝ := fun z ↦ (z.1.1, h z.1)
  have hF : Continuous F := (continuous_fst.comp continuous_subtype_val).prodMk
    hh.domRestrict
  have hFi : Function.Injective F := by
    intro z w he
    change (z.1.1, h z.1) = (w.1.1, h w.1) at he
    have hp := (Prod.mk.inj he).1
    have hr : z.1.2 = w.1.2 := by
      apply hinj z.1.1 z.2.1 z.2.2 w.2.2
      have hv : h (z.1.1, z.1.2) = h (w.1.1, w.1.2) := congrArg Prod.snd he
      rwa [← hp] at hv
    exact Subtype.ext (Prod.ext hp hr)
  let G : S → D := fun q ↦ ⟨(q.1.1, R q.1), q.2.1, (hR q.1 q.2).1⟩
  have hFG : F ∘ G = (Subtype.val : S → P × ℝ) := by
    funext q
    exact Prod.ext rfl (hR q.1 q.2).2
  have hG : Continuous G := (hF.isClosedEmbedding hFi).isEmbedding.continuous_iff.mpr
    (hFG ▸ continuous_subtype_val)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_snd.comp (continuous_subtype_val.comp hG))

theorem exists_uniform_continuous_inverse_of_pos_deriv
    {P : Type*} [TopologicalSpace P] [T2Space P]
    {h dh : P × ℝ → ℝ} {K : Set P} {ρ : ℝ}
    (hK : IsCompact K) (hρ : 0 < ρ)
    (hh : ContinuousOn h (K ×ˢ Icc 0 ρ))
    (hdh : ContinuousOn dh (K ×ˢ Icc 0 ρ))
    (hderiv : ∀ p ∈ K, ∀ r ∈ Icc 0 ρ,
      HasDerivWithinAt (fun t ↦ h (p, t)) (dh (p, r)) (Icc 0 ρ) r)
    (hzero : ∀ p ∈ K, h (p, 0) = 0)
    (hpos : ∀ p ∈ K, 0 < dh (p, 0)) :
    ∃ ε > 0, ε ≤ ρ ∧ ∃ σ > 0, ∃ R : P × ℝ → ℝ,
      ContinuousOn R (K ×ˢ Icc 0 σ) ∧
      (∀ p ∈ K, R (p, 0) = 0) ∧
      ∀ q ∈ K ×ˢ Icc 0 σ,
        R q ∈ Icc 0 ε ∧ h (q.1, R q) = q.2 ∧
        (∀ r ∈ Icc 0 ε, h (q.1, r) = q.2 → r = R q) ∧
        0 < dh (q.1, R q) := by
  classical
  obtain ⟨ε₀, hε₀, hε₀ρ, m₀, hm₀, hb⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound_on_Icc hK hρ hdh hpos
  have hsub₀ : Icc (0 : ℝ) ε₀ ⊆ Icc 0 ρ := Icc_subset_Icc_right hε₀ρ
  obtain ⟨ε, hε, hεε₀, m, hm, hroots⟩ := exists_uniform_unique_root_of_pos_deriv hK hε₀
    (h := fun p r ↦ h (p, r)) (dh := fun p r ↦ dh (p, r))
    (hdh.mono (prod_mono Subset.rfl hsub₀))
    (fun p hp r hr ↦ (hderiv p hp r (hsub₀ hr)).mono hsub₀)
    hzero hpos
  let S := K ×ˢ Icc 0 (m * ε)
  let R : P × ℝ → ℝ := fun q ↦ if hq : q ∈ S then
    ((hroots q.1 hq.1).2.2 q.2 hq.2).exists.choose else 0
  have hR : ∀ q ∈ S, R q ∈ Icc 0 ε ∧ h (q.1, R q) = q.2 := by
    intro q hq
    simp only [R, dite_eq_left hq]
    exact ((hroots q.1 hq.1).2.2 q.2 hq.2).exists.choose_spec
  have hερ : ε ≤ ρ := hεε₀.trans hε₀ρ
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 ρ := Icc_subset_Icc_right hερ
  have hc : ContinuousOn R S := continuousOn_inverse_of_compact hK isCompact_Icc
    (hh.mono (fun _ hz ↦ ⟨hz.1, hsub hz.2⟩))
    (fun p hp ↦ (hroots p hp).1.injOn) hR
  refine ⟨ε, hε, hερ, m * ε, mul_pos hm hε, R, hc, ?_, ?_⟩
  · intro p hp
    have hpS : (p, 0) ∈ S := ⟨hp, le_rfl, (mul_pos hm hε).le⟩
    exact ((hroots p hp).2.2 0 hpS.2).unique (hR (p, 0) hpS)
      ⟨⟨le_rfl, hε.le⟩, hzero p hp⟩
  · intro q hq
    refine ⟨(hR q hq).1, (hR q hq).2, ?_, ?_⟩
    · intro r hr heq
      exact ((hroots q.1 hq.1).2.2 q.2 hq.2).unique ⟨hr, heq⟩ (hR q hq)
    · exact hm₀.trans_le (hb q.1 hq.1 (R q) (Icc_subset_Icc_right hεε₀ (hR q hq).1))

end DifferentialGeometry.Analysis

noncomputable section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem contDiffOn_inverse_of_continuousOn
    {h : E × ℝ → ℝ} {U S : Set (E × ℝ)} {R : E × ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U)
    (hR : ContinuousOn R S)
    (hRU : ∀ q ∈ S, (q.1, R q) ∈ U)
    (heq : ∀ q ∈ S, h (q.1, R q) = q.2)
    (hvertical : ∀ q ∈ S, fderiv ℝ h (q.1, R q) (0, 1) ≠ 0) :
    ContDiffOn ℝ ∞ R S := by
  intro q hq
  obtain ⟨e, hp, _, _, heinv, he, _⟩ := exists_localInverse_preserving_parameter
    hh hU (hRU q hq) (hvertical q hq)
  have heq' : e (q.1, R q) = q := by rw [he, heq q hq]
  have htarget : q ∈ e.target := heq' ▸ e.map_source hp
  have hinv := (heinv.contDiffAt (e.open_target.mem_nhds htarget)).snd
  have hnear : ∀ᶠ z in 𝓝[S] q, (z.1, R z) ∈ e.source :=
    (continuousWithinAt_fst.prodMk (hR q hq)).preimage_mem_nhdsWithin
      (e.open_source.mem_nhds hp)
  have hagree : R =ᶠ[𝓝[S] q] fun z ↦ (e.symm z).2 := by
    filter_upwards [hnear, self_mem_nhdsWithin] with z hz hzS
    have hz' : e (z.1, R z) = z := by rw [he, heq z hzS]
    have h := congrArg Prod.snd (e.left_inv hz)
    simpa only [hz'] using h.symm
  have hat : R q = (e.symm q).2 := by
    have h := congrArg Prod.snd (e.left_inv hp)
    simpa only [heq'] using h.symm
  exact hinv.contDiffWithinAt.congr_of_eventuallyEq hagree hat

theorem exists_uniform_contDiffOn_inverse
    {h : E × ℝ → ℝ} {K : Set E} {U : Set (E × ℝ)} {ρ : ℝ}
    (hK : IsCompact K) (hρ : 0 < ρ)
    (hh : ContDiffOn ℝ ∞ h U) (hU : IsOpen U) (hKU : K ×ˢ Icc 0 ρ ⊆ U)
    (hzero : ∀ p ∈ K, h (p, 0) = 0)
    (hpos : ∀ p ∈ K, 0 < fderiv ℝ h (p, 0) (0, 1)) :
    ∃ ε > 0, ε ≤ ρ ∧ ∃ σ > 0, ∃ R : E × ℝ → ℝ,
      ContDiffOn ℝ ∞ R (K ×ˢ Icc 0 σ) ∧
      (∀ p ∈ K, R (p, 0) = 0) ∧
      ∀ q ∈ K ×ˢ Icc 0 σ,
        R q ∈ Icc 0 ε ∧ h (q.1, R q) = q.2 ∧
        ∀ r ∈ Icc 0 ε, h (q.1, r) = q.2 → r = R q := by
  classical
  let dh : E × ℝ → ℝ := fun z ↦ fderiv ℝ h z (0, 1)
  have hdh : ContinuousOn dh (K ×ˢ Icc 0 ρ) := by
    intro z hz
    exact (((hh.contDiffAt (hU.mem_nhds (hKU hz))).continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have hderiv : ∀ p ∈ K, ∀ r ∈ Icc 0 ρ,
      HasDerivAt (fun t ↦ h (p, t)) (dh (p, r)) r := by
    intro p hp r hr
    exact ((hh.contDiffAt (hU.mem_nhds (hKU ⟨hp, hr⟩))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r
        ((hasDerivAt_const r p).prodMk (hasDerivAt_id r))
  obtain ⟨ε, hε, hερ, σ, hσ, R, hc, hRzero, hR⟩ :=
    exists_uniform_continuous_inverse_of_pos_deriv hK hρ (hh.continuousOn.mono hKU) hdh
      (fun p hp r hr ↦ (hderiv p hp r hr).hasDerivWithinAt) hzero hpos
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 ρ := Icc_subset_Icc_right hερ
  refine ⟨ε, hε, hερ, σ, hσ, R, ?_, hRzero,
    fun q hq ↦ ⟨(hR q hq).1, (hR q hq).2.1, (hR q hq).2.2.1⟩⟩
  exact contDiffOn_inverse_of_continuousOn hh hU hc
    (fun q hq ↦ hKU ⟨hq.1, hsub (hR q hq).1⟩)
    (fun q hq ↦ (hR q hq).2.1)
    (fun q hq ↦ ne_of_gt (hR q hq).2.2.2)

omit [CompleteSpace E] in
theorem exists_uniform_contDiffOn_inverse_of_one_sided [FiniteDimensional ℝ E]
    {h : E × ℝ → ℝ} {K V : Set E} {ρ : ℝ}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) (hρ : 0 < ρ)
    (hh : ContDiffOn ℝ ∞ h (V ×ˢ Icc 0 ρ))
    (hzero : ∀ p ∈ K, h (p, 0) = 0)
    (hpos : ∀ p ∈ K, 0 < fderivWithin ℝ h (V ×ˢ Icc 0 ρ) (p, 0) (0, 1)) :
    ∃ ε > 0, ε ≤ ρ ∧ ∃ σ > 0, ∃ R : E × ℝ → ℝ,
      ContDiffOn ℝ ∞ R (K ×ˢ Icc 0 σ) ∧
      (∀ p ∈ K, R (p, 0) = 0) ∧
      ∀ q ∈ K ×ˢ Icc 0 σ,
        R q ∈ Icc 0 ε ∧ h (q.1, R q) = q.2 ∧
        ∀ r ∈ Icc 0 ε, h (q.1, r) = q.2 → r = R q := by
  let dh : E × ℝ → ℝ := fun z ↦ fderivWithin ℝ h (V ×ˢ Icc 0 ρ) z (0, 1)
  have hdiff : UniqueDiffOn ℝ (V ×ˢ Icc 0 ρ) := hV.uniqueDiffOn.prod (uniqueDiffOn_Icc hρ)
  have hdh : ContinuousOn dh (K ×ˢ Icc 0 ρ) :=
    ((hh.continuousOn_fderivWithin hdiff (by simp)).clm_apply continuousOn_const).mono
      (prod_mono hKV Subset.rfl)
  have hderiv : ∀ p ∈ K, ∀ r ∈ Icc 0 ρ,
      HasDerivWithinAt (fun t ↦ h (p, t)) (dh (p, r)) (Icc 0 ρ) r := by
    intro p hp r hr
    exact ((hh (p, r) ⟨hKV hp, hr⟩).differentiableWithinAt
      (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt r
        ((hasDerivAt_const r p).prodMk (hasDerivAt_id r)).hasDerivWithinAt
        (fun t ht ↦ ⟨hKV hp, ht⟩)
  obtain ⟨ε, hε, hερ, σ, hσ, R, hc, hRzero, hR⟩ :=
    exists_uniform_continuous_inverse_of_pos_deriv hK hρ
      (hh.continuousOn.mono (prod_mono hKV Subset.rfl)) hdh hderiv hzero hpos
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 ρ := Icc_subset_Icc_right hερ
  refine ⟨ε, hε, hερ, σ, hσ, R, ?_, hRzero,
    fun q hq ↦ ⟨(hR q hq).1, (hR q hq).2.1, (hR q hq).2.2.1⟩⟩
  intro q hq
  obtain ⟨gext, W₀, hW₀, hgext, hext⟩ := DifferentialGeometry.Analysis.borel_interval_extend_param
    (fun t p ↦ h (p, t)) ρ hρ V q.1 (by simpa only [hV.interior_eq] using hKV hq.1)
    (hh.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨hz.2, hz.1⟩))
  obtain ⟨W, hWW₀, hW, hqW⟩ := mem_nhds_iff.mp hW₀
  let g : E × ℝ → ℝ := fun z ↦ gext z.2 z.1
  have hg : ContDiffOn ℝ ∞ g (W ×ˢ univ) :=
    hgext.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun z hz ↦ ⟨mem_univ _, hWW₀ hz.1⟩)
  have hgo : IsOpen (W ×ˢ (univ : Set ℝ)) := hW.prod isOpen_univ
  have hgeq : ∀ p ∈ W, ∀ r ∈ Icc 0 ρ, g (p, r) = h (p, r) :=
    fun p hp r hr ↦ hext r hr p (hWW₀ hp)
  let S := (K ×ˢ Icc 0 σ) ∩ (W ×ˢ (univ : Set ℝ))
  have hgderiv : ∀ z ∈ S,
      fderiv ℝ g (z.1, R z) (0, 1) = dh (z.1, R z) := by
    intro z hz
    have hr := hsub (hR z hz.1).1
    have hg' : HasDerivAt (fun r ↦ g (z.1, r))
        (fderiv ℝ g (z.1, R z) (0, 1)) (R z) :=
      ((hg.contDiffAt (hgo.mem_nhds (show (z.1, R z) ∈ W ×ˢ univ from
        ⟨hz.2.1, mem_univ _⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt (R z)
          ((hasDerivAt_const (R z) z.1).prodMk (hasDerivAt_id (R z)))
    have hg'' : HasDerivWithinAt (fun r ↦ g (z.1, r)) (dh (z.1, R z)) (Icc 0 ρ) (R z) :=
      (hderiv z.1 hz.1.1 (R z) hr).congr (hgeq z.1 hz.2.1) (hgeq z.1 hz.2.1 (R z) hr)
    exact (hg'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hρ _ hr)).symm.trans
      (hg''.derivWithin (uniqueDiffOn_Icc hρ _ hr))
  have hs : ContDiffOn ℝ ∞ R S := contDiffOn_inverse_of_continuousOn hg hgo
    (hc.mono inter_subset_left) (fun z hz ↦ ⟨hz.2.1, mem_univ _⟩)
    (fun z hz ↦ (hgeq z.1 hz.2.1 (R z) (hsub (hR z hz.1).1)).trans (hR z hz.1).2.1)
    (fun z hz ↦ by rw [hgderiv z hz]; exact ne_of_gt (hR z hz.1).2.2.2)
  exact (contDiffWithinAt_inter (hgo.mem_nhds ⟨hqW, mem_univ _⟩)).mp (hs q ⟨hq, hqW, mem_univ _⟩)

end DifferentialGeometry.Analysis

end

end
