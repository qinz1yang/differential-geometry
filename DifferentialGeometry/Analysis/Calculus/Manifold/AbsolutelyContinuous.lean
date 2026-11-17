module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Piecewise
public import Mathlib.Geometry.Manifold.HasGroupoid
public import DifferentialGeometry.Analysis.Calculus.AbsolutelyContinuous
public import DifferentialGeometry.Topology.Manifold.CurveChart.Subdivision
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped Manifold Topology Interval

namespace AbsolutelyContinuousOnInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem ae_mdifferentiableAt_of_extChartAt
    {a b : ℝ} {gamma : ℝ → M} (p : M)
    (hAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) a b)
    (hsrc : MapsTo gamma (uIcc a b) (chartAt H p).source) :
    ∀ᵐ r ∂volume.restrict (uIcc a b), MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r := by
  have hmaps : MapsTo ((extChartAt I p) ∘ gamma) (uIcc a b)
      (extChartAt I p).target := by
    intro r hr
    exact (extChartAt I p).map_source (by
      simpa only [extChartAt_source] using hsrc hr)
  have hcont : ContinuousOn gamma (uIcc a b) := by
    have h := (continuousOn_extChartAt_symm p).comp hAC.continuousOn hmaps
    refine h.congr ?_
    intro r hr
    exact ((extChartAt I p).left_inv (by
      simpa only [extChartAt_source] using hsrc hr)).symm
  have hmem : ∀ᵐ r ∂volume.restrict (uIcc a b), r ∈ Ioo (min a b) (max a b) := by
    rw [uIcc, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hdiff : ∀ᵐ r ∂volume.restrict (uIcc a b),
      r ∈ uIcc a b → DifferentiableAt ℝ ((extChartAt I p) ∘ gamma) r :=
    ae_mono Measure.restrict_le_self
      hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [hdiff, hmem] with r hr hri
  have hcc : r ∈ uIcc a b := ⟨hri.1.le, hri.2.le⟩
  apply (mdifferentiableAt_iff_target_of_mem_source (hsrc hcc)).mpr
  refine ⟨(hcont r hcc).continuousAt (Icc_mem_nhds hri.1 hri.2), ?_⟩
  exact mdifferentiableAt_iff_differentiableAt.mpr (hr hcc)

end AbsolutelyContinuousOnInterval

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

def absolutelyContinuousOnInterval (gamma : ℝ → M) (a b : ℝ) : Prop :=
  ContinuousOn gamma (uIcc a b) ∧
    ∀ (p : M) (c d : ℝ), uIcc c d ⊆ uIcc a b →
      MapsTo gamma (uIcc c d) (chartAt H p).source →
      AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) c d

variable {I} {gamma : ℝ → M} {a b c d : ℝ}

theorem absolutelyContinuousOnInterval_continuousOn
    (h : absolutelyContinuousOnInterval I gamma a b) :
    ContinuousOn gamma (uIcc a b) := h.1

theorem absolutelyContinuousOnInterval_mono
    (h : absolutelyContinuousOnInterval I gamma a b) (hsub : uIcc c d ⊆ uIcc a b) :
    absolutelyContinuousOnInterval I gamma c d :=
  ⟨h.1.mono hsub, fun p e f hef hmaps => h.2 p e f (hef.trans hsub) hmaps⟩

theorem absolutelyContinuousOnInterval_symm
    (h : absolutelyContinuousOnInterval I gamma a b) :
    absolutelyContinuousOnInterval I gamma b a := by
  simpa only [absolutelyContinuousOnInterval, uIcc_comm] using h

variable [IsManifold I 1 M]

theorem absolutelyContinuousOnInterval_of_contMDiffOn
    (h : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (uIcc a b)) :
    absolutelyContinuousOnInterval I gamma a b := by
  refine ⟨h.continuousOn, fun p c d hsub hmaps => ?_⟩
  exact ((contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).comp
    (h.mono hsub) hmaps).contDiffOn.absolutelyContinuousOnInterval

variable [FiniteDimensional ℝ E]

theorem absolutelyContinuousOnInterval_ae_mdifferentiableAt
    (h : absolutelyContinuousOnInterval I gamma a b) :
    ∀ᵐ t ∂volume.restrict (uIcc a b), MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t := by
  have hlocal : ∀ t ∈ Ioo (min a b) (max a b), ∃ c d : ℝ,
      Icc c d ∈ 𝓝 t ∧
      ∀ᵐ r ∂volume.restrict (Icc c d), MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r := by
    intro t ht
    have htcc : t ∈ uIcc a b := ⟨ht.1.le, ht.2.le⟩
    have hcont := (h.1 t htcc).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsrc : gamma ⁻¹' (chartAt H (gamma t)).source ∈ 𝓝 t :=
      hcont.preimage_mem_nhds ((chartAt H (gamma t)).open_source.mem_nhds (mem_chart_source H (gamma t)))
    obtain ⟨c, d, htcd, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
      (inter_mem (Icc_mem_nhds ht.1 ht.2) hsrc)
    have hcd : c ≤ d := htcd.1.trans htcd.2
    have hmaps : MapsTo gamma (uIcc c d) (chartAt H (gamma t)).source := by
      rw [uIcc_of_le hcd]
      exact fun r hr => (hsub hr).2
    have hac := h.2 (gamma t) c d (by
      rw [uIcc_of_le hcd]
      exact fun r hr => (hsub hr).1) hmaps
    refine ⟨c, d, hnhds, ?_⟩
    simpa only [uIcc_of_le hcd] using hac.ae_mdifferentiableAt_of_extChartAt (gamma t) hmaps
  choose c d hnhds hae using hlocal
  obtain ⟨s, hs, hcover⟩ := (isLindelof_iff_lindelofSpace.mpr
    (inferInstance : LindelofSpace (Ioo (min a b) (max a b)))).elim_nhds_subcover'
      (fun t ht => Icc (c t ht) (d t ht)) hnhds
  have hunion : ∀ᵐ r ∂volume.restrict
      (⋃ t ∈ s, Icc (c t t.2) (d t t.2)), MDifferentiableAt 𝓘(ℝ, ℝ) I gamma r :=
    (ae_restrict_biUnion_iff _ hs _).mpr (fun t _ => hae t t.2)
  have hinner := ae_mono (Measure.restrict_mono_set volume hcover) hunion
  rw [uIcc, ← restrict_Ioo_eq_restrict_Icc]
  exact hinner

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem absolutelyContinuousOnInterval_piecewise_Iic
    {alpha beta : ℝ → M} {a c b : ℝ}
    (hα : absolutelyContinuousOnInterval I alpha a c)
    (hβ : absolutelyContinuousOnInterval I beta c b)
    (hac : a ≤ c) (hcb : c ≤ b) (hnode : alpha c = beta c) :
    absolutelyContinuousOnInterval I (piecewise (Iic c) alpha beta) a b := by
  classical
  let gamma := piecewise (Iic c) alpha beta
  have hleft : ∀ t ≤ c, gamma t = alpha t := fun t ht => piecewise_eq_of_mem _ _ _ ht
  have hright : ∀ t, c ≤ t → gamma t = beta t := by
    intro t ht
    by_cases htc : t = c
    · subst t
      exact (hleft c le_rfl).trans hnode
    · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr (lt_of_le_of_ne ht (Ne.symm htc)))
  constructor
  · rw [uIcc_of_le (hac.trans hcb)]
    apply ContinuousOn.piecewise
    · intro t ht
      have htc : t = c := by simpa only [frontier_Iic, mem_singleton_iff] using ht.2
      simpa only [htc] using hnode
    · apply hα.1.mono
      rw [isClosed_Iic.closure_eq, uIcc_of_le hac]
      exact fun t ht => ⟨ht.1.1, ht.2⟩
    · apply hβ.1.mono
      rw [compl_Iic, closure_Ioi, uIcc_of_le hcb]
      exact fun t ht => ⟨ht.2, ht.1.2⟩
  have hordered : ∀ (p : M) (x y : ℝ), x ≤ y → Icc x y ⊆ Icc a b →
      MapsTo gamma (Icc x y) (chartAt H p).source →
      AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ gamma) x y := by
    intro p x y hxy hsub hsrc
    have hax : a ≤ x := (hsub (left_mem_Icc.mpr hxy)).1
    have hyb : y ≤ b := (hsub (right_mem_Icc.mpr hxy)).2
    by_cases hyc : y ≤ c
    · have hsrα : MapsTo alpha (uIcc x y) (chartAt H p).source := by
        rw [uIcc_of_le hxy]
        intro t ht
        rw [← hleft t (ht.2.trans hyc)]
        exact hsrc ht
      have hsα : uIcc x y ⊆ uIcc a c := by
        rw [uIcc_of_le hxy, uIcc_of_le hac]
        exact Icc_subset_Icc hax hyc
      apply (hα.2 p x y hsα hsrα).congr
      intro t ht
      dsimp only [Function.comp_apply]
      rw [hleft t ((show t ≤ y from (show t ∈ Icc x y by simpa only [uIcc_of_le hxy] using ht).2).trans hyc)]
    by_cases hcx : c ≤ x
    · have hsrβ : MapsTo beta (uIcc x y) (chartAt H p).source := by
        rw [uIcc_of_le hxy]
        intro t ht
        rw [← hright t (hcx.trans ht.1)]
        exact hsrc ht
      have hsβ : uIcc x y ⊆ uIcc c b := by
        rw [uIcc_of_le hxy, uIcc_of_le hcb]
        exact Icc_subset_Icc hcx hyb
      apply (hβ.2 p x y hsβ hsrβ).congr
      intro t ht
      dsimp only [Function.comp_apply]
      rw [hright t (hcx.trans (show x ≤ t from (show t ∈ Icc x y by simpa only [uIcc_of_le hxy] using ht).1))]
    have hxc : x ≤ c := (lt_of_not_ge hcx).le
    have hcy : c ≤ y := (lt_of_not_ge hyc).le
    have hsrα : MapsTo alpha (uIcc x c) (chartAt H p).source := by
      rw [uIcc_of_le hxc]
      intro t ht
      rw [← hleft t ht.2]
      exact hsrc ⟨ht.1, ht.2.trans hcy⟩
    have hsrβ : MapsTo beta (uIcc c y) (chartAt H p).source := by
      rw [uIcc_of_le hcy]
      intro t ht
      rw [← hright t ht.1]
      exact hsrc ⟨hxc.trans ht.1, ht.2⟩
    have hsα : uIcc x c ⊆ uIcc a c := by
      rw [uIcc_of_le hxc, uIcc_of_le hac]
      exact Icc_subset_Icc_left hax
    have hsβ : uIcc c y ⊆ uIcc c b := by
      rw [uIcc_of_le hcy, uIcc_of_le hcb]
      exact Icc_subset_Icc_right hyb
    have hjoin := (hα.2 p x c hsα hsrα).piecewise_Iic hxc hcy
      (hβ.2 p c y hsβ hsrβ) (congrArg (extChartAt I p) hnode)
    apply hjoin.congr
    intro t _
    by_cases htc : t ≤ c
    · simp only [piecewise_eq_of_mem (Iic c) _ _ htc, Function.comp_apply, hleft t htc]
    · simp only [piecewise_eq_of_notMem (Iic c) _ _ htc, Function.comp_apply,
        hright t (le_of_not_ge htc)]
  intro p x y hsub hsrc
  rcases le_total x y with hxy | hyx
  · apply hordered p x y hxy
    · simpa only [uIcc_of_le hxy, uIcc_of_le (hac.trans hcb)] using hsub
    · simpa only [uIcc_of_le hxy] using hsrc
  · apply AbsolutelyContinuousOnInterval.symm
    apply hordered p y x hyx
    · simpa only [uIcc_of_ge hyx, uIcc_of_le (hac.trans hcb)] using hsub
    · simpa only [uIcc_of_ge hyx] using hsrc

end Manifold

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem absolutelyContinuousOnInterval_congr
    {gamma eta : ℝ → M} {a b : ℝ}
    (h : absolutelyContinuousOnInterval I gamma a b) (heq : EqOn gamma eta (uIcc a b)) :
    absolutelyContinuousOnInterval I eta a b := by
  refine ⟨h.1.congr (fun t ht => (heq ht).symm), ?_⟩
  intro p c d hsub hsrc
  have hsrc' : MapsTo gamma (uIcc c d) (chartAt H p).source := by
    intro t ht
    rw [heq (hsub ht)]
    exact hsrc ht
  apply (h.2 p c d hsub hsrc').congr
  intro t ht
  exact congrArg (extChartAt I p) (heq (hsub ht))

theorem absolutelyContinuousOnInterval_subtype_of_val
    (U : TopologicalSpace.Opens M) {eta : ℝ → U} {a b : ℝ}
    (h : absolutelyContinuousOnInterval I (Subtype.val ∘ eta) a b) :
    absolutelyContinuousOnInterval I eta a b := by
  have hcont : ContinuousOn eta (uIcc a b) := by
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr h.1
  refine ⟨hcont, ?_⟩
  intro p c d hsub hsrc
  have hsrc' : MapsTo (Subtype.val ∘ eta) (uIcc c d) (chartAt H p.val).source := by
    intro t ht
    have hp := hsrc ht
    simpa only [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source,
      mem_preimage, Function.comp_apply] using hp
  have hac := h.2 p.val c d hsub hsrc'
  exact hac

theorem exists_absolutelyContinuousOnInterval_openSubtype
    (U : TopologicalSpace.Opens M) {gamma : ℝ → M} {a b : ℝ}
    (h : absolutelyContinuousOnInterval I gamma a b)
    (hU : MapsTo gamma (uIcc a b) U) :
    ∃ eta : ℝ → U, absolutelyContinuousOnInterval I eta a b ∧
      EqOn (Subtype.val ∘ eta) gamma (uIcc a b) := by
  classical
  let eta : ℝ → U := fun t => if ht : t ∈ uIcc a b then ⟨gamma t, hU ht⟩
    else ⟨gamma a, hU left_mem_uIcc⟩
  have heq : EqOn (Subtype.val ∘ eta) gamma (uIcc a b) := by
    intro t ht
    simp only [eta, dite_eq_left ht, Function.comp_apply]
  refine ⟨eta, ?_, heq⟩
  apply absolutelyContinuousOnInterval_subtype_of_val U
  exact absolutelyContinuousOnInterval_congr h heq.symm

end Manifold

namespace Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

theorem absolutelyContinuousOnInterval_of_extChartAt
    {γ : ℝ → M} {a b : ℝ} (p : M)
    (hsrc : MapsTo γ (uIcc a b) (chartAt H p).source)
    (hAC : AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ γ) a b) :
    absolutelyContinuousOnInterval I γ a b := by
  have hsrc' : MapsTo γ (uIcc a b) (extChartAt I p).source := by
    simpa only [extChartAt_source] using hsrc
  have hcont : ContinuousOn γ (uIcc a b) := by
    have hmaps : MapsTo ((extChartAt I p) ∘ γ) (uIcc a b) (extChartAt I p).target :=
      fun r hr => (extChartAt I p).map_source (hsrc' hr)
    have hc := (continuousOn_extChartAt_symm p).comp hAC.continuousOn hmaps
    apply hc.congr
    intro r hr
    exact ((extChartAt I p).left_inv (hsrc' hr)).symm
  refine ⟨hcont, ?_⟩
  intro q c d hsub hqsrc
  let F : E → E := extChartAt I q ∘ (extChartAt I p).symm
  let K : Set E := ((extChartAt I p) ∘ γ) '' uIcc c d
  have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn (hAC.continuousOn.mono hsub)
  have hKcoord : K ⊆ ((extChartAt I p).symm ≫ extChartAt I q).source := by
    rintro x ⟨r, hr, rfl⟩
    refine ⟨(extChartAt I p).map_source (hsrc' (hsub hr)), ?_⟩
    change (extChartAt I p).symm ((extChartAt I p) (γ r)) ∈ (extChartAt I q).source
    rw [(extChartAt I p).left_inv (hsrc' (hsub hr))]
    simpa only [extChartAt_source] using hqsrc hr
  have hlocal : LocallyLipschitzOn K F := by
    intro x hx
    have hcoord := contDiffWithinAt_ext_coord_change (I := I) (n := (1 : WithTop ℕ∞)) q p (hKcoord hx)
    have hcd : ContDiffAt ℝ 1 F x := by
      apply hcoord.contDiffAt
      simp only [ModelWithCorners.range_eq_univ, univ_mem]
    obtain ⟨C, V, hV, hCV⟩ := hcd.exists_lipschitzOnWith
    exact ⟨C, V, mem_nhdsWithin_of_mem_nhds hV, hCV⟩
  obtain ⟨C, hC⟩ := hlocal.exists_lipschitzOnWith_of_compact hK
  have hh := hC.comp_absolutelyContinuousOnInterval
    (fun r hr => mem_image_of_mem _ hr) (hAC.mono hsub)
  apply hh.congr
  intro r hr
  change (extChartAt I q) ((extChartAt I p).symm ((extChartAt I p) (γ r))) =
    (extChartAt I q) (γ r)
  rw [(extChartAt I p).left_inv (hsrc' (hsub hr))]

omit [I.Boundaryless] [IsManifold I 1 M] in
theorem absolutelyContinuousOnInterval_of_finite_partition
    {γ : ℝ → M} {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hpiece : ∀ i : Fin m, absolutelyContinuousOnInterval I γ (t i.castSucc) (t i.succ)) :
    absolutelyContinuousOnInterval I γ (t 0) (t (Fin.last m)) := by
  have hprefix (k : Fin (m + 1)) : absolutelyContinuousOnInterval I γ (t 0) (t k) := by
    induction k using Fin.induction with
    | zero =>
      have hconst : absolutelyContinuousOnInterval I (fun _ : ℝ => γ (t 0)) (t 0) (t 0) := by
        refine ⟨continuousOn_const, ?_⟩
        intro p c d _ _
        exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval :
          AbsolutelyContinuousOnInterval (fun _ : ℝ => extChartAt I p (γ (t 0))) c d)
      apply absolutelyContinuousOnInterval_congr hconst
      intro r hr
      have heq : r = t 0 := by simpa only [uIcc_self, mem_singleton_iff] using hr
      subst r
      rfl
    | succ k ih =>
      have hh := absolutelyContinuousOnInterval_piecewise_Iic ih (hpiece k)
        (ht (Fin.zero_le _)) (ht k.castSucc_le_succ) rfl
      simpa only [Set.piecewise_same] using hh
  exact hprefix (Fin.last m)

end Manifold

open scoped ContDiff

namespace Manifold

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

theorem absolutelyContinuousOnInterval_comp_contMDiff
    {gamma : ℝ → M} {a b : ℝ} (hgamma : absolutelyContinuousOnInterval I gamma a b)
    {f : M → N} (hf : ContMDiff I J 1 f) :
    absolutelyContinuousOnInterval J (f ∘ gamma) a b := by
  have hpart (q : N) (c d : ℝ) (hcd : c ≤ d)
      (hsub : uIcc c d ⊆ uIcc a b)
      (hmaps : MapsTo (f ∘ gamma) (uIcc c d) (chartAt H' q).source) :
      AbsolutelyContinuousOnInterval ((extChartAt J q) ∘ f ∘ gamma) c d := by
    obtain ⟨t, ht0, htmono, ⟨m, hm⟩, hcharts⟩ :=
      DifferentialGeometry.Geometry.exists_chart_subdivision (H := H) hcd
        (hgamma.1.mono (Icc_subset_uIcc.trans hsub))
    have hsegment (n : ℕ) : AbsolutelyContinuousOnInterval
        ((extChartAt J q) ∘ f ∘ gamma) (t n).val (t (n + 1)).val := by
      have hle : (t n).val ≤ (t (n + 1)).val := htmono (Nat.le_succ n)
      have hseg : uIcc (t n).val (t (n + 1)).val ⊆ uIcc c d := by
        rw [uIcc_of_le hle, uIcc_of_le hcd]
        exact Icc_subset_Icc (t n).property.1 (t (n + 1)).property.2
      obtain ⟨p, hp⟩ := hcharts n
      have hsrc : MapsTo gamma (uIcc (t n).val (t (n + 1)).val) (chartAt H p).source := by
        simpa only [uIcc_of_le hle] using hp
      have hAC := hgamma.2 p (t n).val (t (n + 1)).val (hseg.trans hsub) hsrc
      let K := ((extChartAt I p) ∘ gamma) '' uIcc (t n).val (t (n + 1)).val
      have hK : IsCompact K := isCompact_uIcc.image_of_continuousOn hAC.continuousOn
      have hKr : K ⊆ range I := by
        rintro x ⟨r, hr, rfl⟩
        exact extChartAt_target_subset_range p ((extChartAt I p).map_source
          (by simpa only [extChartAt_source] using hsrc hr))
      have hloc : LocallyLipschitzOn K ((extChartAt J q) ∘ f ∘ (extChartAt I p).symm) := by
        rintro x ⟨r, hr, rfl⟩
        have hC := ((contMDiffAt_iff_of_mem_source (hsrc hr) (hmaps (hseg hr))).mp
          (hf.contMDiffAt (x := gamma r))).2
        obtain ⟨L, V, hV, hLip⟩ := hC.exists_lipschitzOnWith I.convex_range
        exact ⟨L, V, nhdsWithin_mono _ hKr hV, hLip⟩
      obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hK
      have h := hLip.comp_absolutelyContinuousOnInterval
        (fun r hr => mem_image_of_mem ((extChartAt I p) ∘ gamma) hr) hAC
      apply h.congr
      intro r hr
      dsimp only [Function.comp_apply]
      rw [(extChartAt I p).left_inv (by simpa only [extChartAt_source] using hsrc hr)]
    have hjoin (n : ℕ) : AbsolutelyContinuousOnInterval
        ((extChartAt J q) ∘ f ∘ gamma) c (t n).val := by
      induction n with
      | zero => rw [ht0]
      | succ n ih =>
        simpa only [Set.piecewise_same] using
          AbsolutelyContinuousOnInterval.piecewise_Iic (t n).property.1
            (htmono (Nat.le_succ n)) ih (hsegment n) rfl
    simpa only [hm m le_rfl] using hjoin m
  refine ⟨hf.continuous.comp_continuousOn hgamma.1, ?_⟩
  intro q c d hsub hmaps
  rcases le_total c d with hcd | hdc
  · exact hpart q c d hcd hsub hmaps
  · exact (hpart q d c hdc (by simpa only [uIcc_comm] using hsub)
      (by simpa only [uIcc_comm] using hmaps)).symm

end Manifold

private theorem absolutelyContinuousOnInterval_same {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) (t : ℝ) : AbsolutelyContinuousOnInterval f t t := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
  intro x hx y hy
  rw [uIcc_self, mem_singleton_iff] at hx hy
  simp [hx, hy]

theorem AbsolutelyContinuousOnInterval.of_forall_nhds {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ t ∈ Icc c d, ∃ U ∈ 𝓝 t, ∀ x y, x ≤ y → Icc x y ⊆ U → Icc x y ⊆ Icc c d →
      AbsolutelyContinuousOnInterval f x y) :
    AbsolutelyContinuousOnInterval f c d := by
  choose U hU hP using h
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := c) (b := d))
    (c := fun t : Icc c d => interior (U t.1 t.2)) (fun _ => isOpen_interior)
    (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hU t ht)⟩)
  obtain ⟨N, hN⟩ := exists_nat_gt ((d - c) / δ)
  have hNpos : (0 : ℝ) < N := (div_nonneg (sub_nonneg.2 hcd) hδ.le).trans_lt hN
  set w := (d - c) / N with hw
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.2 hcd) hNpos.le
  have hwδ : w < δ := by
    rw [hw, div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hend : c + N * w = d := by
    rw [hw]
    field_simp
    ring
  have hstep : ∀ k : ℕ, k < N →
      AbsolutelyContinuousOnInterval f (c + k * w) (c + (k + 1) * w) := by
    intro k hk
    have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
    have hkw : ((k : ℝ) + 1) * w ≤ N * w := mul_le_mul_of_nonneg_right hk' hw0
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hx : c + k * w ∈ Icc c d := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨i, hi⟩ := hball _ hx
    apply hP i.1 i.2 _ _ (by nlinarith)
    · intro y hy
      apply interior_subset
      apply hi
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> nlinarith [hy.1, hy.2]
    · intro y hy
      exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have hall : ∀ k : ℕ, k ≤ N → AbsolutelyContinuousOnInterval f c (c + k * w) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [Nat.cast_zero, zero_mul, add_zero] using absolutelyContinuousOnInterval_same f c
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      have hj := AbsolutelyContinuousOnInterval.piecewise_Iic
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : c ≤ c + k * w)
        (by nlinarith : c + k * w ≤ c + (k + 1) * w) (ih hk'.le) (hstep k hk') rfl
      rw [piecewise_same] at hj
      simpa only [Nat.cast_succ] using hj
  simpa only [hend] using hall N le_rfl

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem absolutelyContinuousOnInterval_same (γ : ℝ → M) (t : ℝ) :
    absolutelyContinuousOnInterval I γ t t := by
  refine ⟨by rw [uIcc_self]; exact continuousOn_singleton _ _, fun p c d hsub _ => ?_⟩
  have hc : c = t := by simpa using hsub left_mem_uIcc
  have hd : d = t := by simpa using hsub right_mem_uIcc
  subst hc hd
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := 0)
  intro x hx y hy
  rw [uIcc_self, mem_singleton_iff] at hx hy
  simp [hx, hy]

theorem absolutelyContinuousOnInterval_of_forall_left_right {γ : ℝ → M} {c d : ℝ}
    (hcd : c ≤ d)
    (hleft : ∀ t ∈ Ioc c d, ∃ s < t, absolutelyContinuousOnInterval I γ s t)
    (hright : ∀ t ∈ Ico c d, ∃ s, t < s ∧ absolutelyContinuousOnInterval I γ t s) :
    absolutelyContinuousOnInterval I γ c d := by
  have hL : ∀ t ∈ Icc c d, ∃ s < t, ∀ x y, s ≤ x → y ≤ t → x ≤ y → c ≤ x →
      absolutelyContinuousOnInterval I γ x y := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · refine ⟨t - 1, by linarith, fun x y _ hy hxy hx => ?_⟩
      have hxy' : x = y := by linarith
      subst hxy'
      exact absolutelyContinuousOnInterval_same γ x
    · obtain ⟨s, hs, hac⟩ := hleft t ⟨h, ht.2⟩
      refine ⟨s, hs, fun x y hx hy hxy _ => absolutelyContinuousOnInterval_mono hac ?_⟩
      rw [uIcc_of_le hxy, uIcc_of_le hs.le]
      exact Icc_subset_Icc hx hy
  have hR : ∀ t ∈ Icc c d, ∃ s, t < s ∧ ∀ x y, t ≤ x → y ≤ s → x ≤ y → y ≤ d →
      absolutelyContinuousOnInterval I γ x y := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · refine ⟨t + 1, by linarith, fun x y hx _ hxy hy => ?_⟩
      have hxy' : x = y := by linarith
      subst hxy'
      exact absolutelyContinuousOnInterval_same γ x
    · obtain ⟨s, hs, hac⟩ := hright t ⟨ht.1, h⟩
      refine ⟨s, hs, fun x y hx hy hxy _ => absolutelyContinuousOnInterval_mono hac ?_⟩
      rw [uIcc_of_le hxy, uIcc_of_le hs.le]
      exact Icc_subset_Icc hx hy
  choose sL hsL hPL using hL
  choose sR hsR hPR using hR
  refine ⟨?_, fun p c' d' hsub hsrc => ?_⟩
  · rw [uIcc_of_le hcd]
    intro t ht
    have hl : ContinuousWithinAt γ (Icc c t) t := by
      have hle := max_le (hsL t ht).le ht.1
      have hac := hPL t ht (max (sL t ht) c) t (le_max_left _ _) le_rfl hle (le_max_right _ _)
      have hc := hac.1 t (by rw [uIcc_of_le hle]; exact ⟨hle, le_rfl⟩)
      rw [uIcc_of_le hle] at hc
      exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi (sL t ht), isOpen_Ioi,
        hsL t ht, fun y hy => ⟨max_le hy.1.le hy.2.1, hy.2.2⟩⟩)
    have hr : ContinuousWithinAt γ (Icc t d) t := by
      have hle := le_min (hsR t ht).le ht.2
      have hac := hPR t ht t (min (sR t ht) d) le_rfl (min_le_left _ _) hle (min_le_right _ _)
      have hc := hac.1 t (by rw [uIcc_of_le hle]; exact ⟨le_rfl, hle⟩)
      rw [uIcc_of_le hle] at hc
      exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio (sR t ht), isOpen_Iio,
        hsR t ht, fun y hy => ⟨hy.2.1, le_min hy.1.le hy.2.2⟩⟩)
    have hu := hl.union hr
    rwa [Icc_union_Icc_eq_Icc ht.1 ht.2] at hu
  have hmain : ∀ c' d', c' ≤ d' → Icc c' d' ⊆ Icc c d →
      MapsTo γ (Icc c' d') (chartAt H p).source →
      AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ γ) c' d' := by
    intro c' d' hcd' hsub' hsrc'
    have heuc : ∀ x y, x ≤ y → Icc x y ⊆ Icc c' d' →
        absolutelyContinuousOnInterval I γ x y →
        AbsolutelyContinuousOnInterval ((extChartAt I p) ∘ γ) x y := by
      intro x y hxy hxy' hac
      exact hac.2 p x y subset_rfl (by rw [uIcc_of_le hxy]; exact hsrc'.mono_left hxy')
    apply AbsolutelyContinuousOnInterval.of_forall_nhds hcd'
    intro t ht
    have htc := hsub' ht
    refine ⟨Ioo (sL t htc) (sR t htc), Ioo_mem_nhds (hsL t htc) (hsR t htc),
      fun x y hxy hU hI => ?_⟩
    have hx : x ∈ Icc x y := left_mem_Icc.2 hxy
    have hy : y ∈ Icc x y := right_mem_Icc.2 hxy
    have hxc : c ≤ x := (hsub' (hI hx)).1
    have hyd : y ≤ d := (hsub' (hI hy)).2
    by_cases hyt : y ≤ t
    · exact heuc x y hxy hI (hPL t htc x y (hU hx).1.le hyt hxy hxc)
    by_cases htx : t ≤ x
    · exact heuc x y hxy hI (hPR t htc x y htx (hU hy).2.le hxy hyd)
    rw [not_le] at hyt htx
    have h1 := heuc x t htx.le (fun r hr => hI ⟨hr.1, hr.2.trans hyt.le⟩)
      (hPL t htc x t (hU hx).1.le le_rfl htx.le hxc)
    have h2 := heuc t y hyt.le (fun r hr => hI ⟨htx.le.trans hr.1, hr.2⟩)
      (hPR t htc t y le_rfl (hU hy).2.le hyt.le hyd)
    have hj := AbsolutelyContinuousOnInterval.piecewise_Iic htx.le hyt.le h1 h2 rfl
    rwa [piecewise_same] at hj
  rcases le_total c' d' with h | h
  · exact hmain c' d' h (by rw [← uIcc_of_le h, ← uIcc_of_le hcd]; exact hsub)
      (by rw [← uIcc_of_le h]; exact hsrc)
  · exact (hmain d' c' h (by rw [← uIcc_of_le h, ← uIcc_of_le hcd, uIcc_comm]; exact hsub)
      (by rw [← uIcc_of_le h, uIcc_comm]; exact hsrc)).symm

theorem absolutelyContinuousOnInterval_of_subset_iUnion_Icc {ι : Type*} [Finite ι]
    (l r : ι → ℝ) {γ : ℝ → M} {c d : ℝ} (hcd : c ≤ d)
    (hcover : Icc c d ⊆ ⋃ j, Icc (l j) (r j))
    (hac : ∀ j, absolutelyContinuousOnInterval I γ (l j) (r j)) :
    absolutelyContinuousOnInterval I γ c d := by
  classical
  apply absolutelyContinuousOnInterval_of_forall_left_right hcd
  · intro t ht
    let A : ι → Set ℝ := fun j => if r j < t then Icc (l j) (r j) else ∅
    have hA : IsClosed (⋃ j, A j) := isClosed_iUnion_of_finite (fun j => by
      simp only [A]
      split_ifs
      exacts [isClosed_Icc, isClosed_empty])
    have htA : t ∉ ⋃ j, A j := by
      simp only [A, mem_iUnion]
      rintro ⟨j, hj⟩
      split_ifs at hj with h
      exacts [(not_le.2 h) hj.2, hj]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl t htA
    set s := max c (t - ε / 2)
    have hst : s < t := max_lt ht.1 (by linarith)
    have hs : s ∈ Icc c d := ⟨le_max_left _ _, hst.le.trans ht.2⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hs)
    have hrt : t ≤ r j := by
      by_contra h
      apply hball (show s ∈ Metric.ball t ε from ?_)
      · exact mem_iUnion.2 ⟨j, by simp only [A, ite_eq_left (not_le.1 h)]; exact hj⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right c (t - ε / 2)]
    refine ⟨s, hst, absolutelyContinuousOnInterval_mono (hac j) ?_⟩
    rw [uIcc_of_le hst.le, uIcc_of_le (hj.1.trans (hst.le.trans hrt))]
    exact Icc_subset_Icc hj.1 hrt
  · intro t ht
    let A : ι → Set ℝ := fun j => if t < l j then Icc (l j) (r j) else ∅
    have hA : IsClosed (⋃ j, A j) := isClosed_iUnion_of_finite (fun j => by
      simp only [A]
      split_ifs
      exacts [isClosed_Icc, isClosed_empty])
    have htA : t ∉ ⋃ j, A j := by
      simp only [A, mem_iUnion]
      rintro ⟨j, hj⟩
      split_ifs at hj with h
      exacts [(not_le.2 h) hj.1, hj]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl t htA
    set s := min d (t + ε / 2)
    have hst : t < s := lt_min ht.2 (by linarith)
    have hs : s ∈ Icc c d := ⟨ht.1.trans hst.le, min_le_left _ _⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hs)
    have hlt : l j ≤ t := by
      by_contra h
      apply hball (show s ∈ Metric.ball t ε from ?_)
      · exact mem_iUnion.2 ⟨j, by simp only [A, ite_eq_left (not_le.1 h)]; exact hj⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right d (t + ε / 2)]
    refine ⟨s, hst, absolutelyContinuousOnInterval_mono (hac j) ?_⟩
    rw [uIcc_of_le hst.le, uIcc_of_le (hlt.trans (hst.le.trans hj.2))]
    exact Icc_subset_Icc hlt hj.2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

theorem absolutelyContinuousOnInterval_comp_of_contMDiffOn [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold J 1 N] {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I J 1 f U) {γ : ℝ → M} {a b : ℝ}
    (hγ : absolutelyContinuousOnInterval I γ a b) (hmaps : MapsTo γ (uIcc a b) U) :
    absolutelyContinuousOnInterval J (f ∘ γ) a b := by
  refine ⟨hf.continuousOn.comp hγ.1 hmaps, fun p c d hsub hsrc => ?_⟩
  have hmain : ∀ c d, c ≤ d → uIcc c d ⊆ uIcc a b →
      MapsTo (f ∘ γ) (Icc c d) (chartAt G p).source →
      AbsolutelyContinuousOnInterval ((extChartAt J p) ∘ f ∘ γ) c d := by
    intro c d hcd hsub hsrc
    apply AbsolutelyContinuousOnInterval.of_forall_nhds hcd
    intro t ht
    have htab : t ∈ uIcc a b := hsub (by rw [uIcc_of_le hcd]; exact ht)
    have hfq : ContMDiffAt I J 1 f (γ t) := hf.contMDiffAt (hU.mem_nhds (hmaps htab))
    have hsm := (contMDiffAt_iff_of_mem_source (mem_chart_source H (γ t)) (hsrc ht)).1 hfq
    rw [I.range_eq_univ, contDiffWithinAt_univ] at hsm
    obtain ⟨K, V, hV, hLip⟩ := hsm.2.exists_lipschitzOnWith
    have hS : (chartAt H (γ t)).source ∩ extChartAt I (γ t) ⁻¹' V ∈ 𝓝 (γ t) :=
      inter_mem ((chartAt H (γ t)).open_source.mem_nhds (mem_chart_source H (γ t)))
        ((continuousAt_extChartAt (γ t)).preimage_mem_nhds hV)
    have hcw : ContinuousWithinAt γ (Icc c d) t :=
      (hγ.1 t htab).mono (by rw [← uIcc_of_le hcd]; exact hsub)
    obtain ⟨W, hW, hWsub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hcw.preimage_mem_nhdsWithin hS)
    refine ⟨W, hW, fun x y hxy hxW hxI => ?_⟩
    have hmapsW : MapsTo γ (uIcc x y)
        ((chartAt H (γ t)).source ∩ extChartAt I (γ t) ⁻¹' V) := by
      rw [uIcc_of_le hxy]
      exact fun r hr => hWsub ⟨hxW hr, hxI hr⟩
    have hsubxy : uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le hxy]
      exact hxI.trans (by rw [← uIcc_of_le hcd]; exact hsub)
    have hac := hγ.2 (γ t) x y hsubxy (fun r hr => (hmapsW hr).1)
    have hcomp := hLip.comp_absolutelyContinuousOnInterval (fun r hr => (hmapsW hr).2) hac
    apply AbsolutelyContinuousOnInterval.congr hcomp
    intro r hr
    have hsrc' : γ r ∈ (extChartAt I (γ t)).source := by
      rw [extChartAt_source]
      exact (hmapsW hr).1
    simp only [Function.comp_apply, (extChartAt I (γ t)).left_inv hsrc']
  rcases le_total c d with h | h
  · exact hmain c d h hsub (by rw [← uIcc_of_le h]; exact hsrc)
  · exact (hmain d c h (by rw [uIcc_comm]; exact hsub)
      (by rw [← uIcc_of_le h, uIcc_comm]; exact hsrc)).symm

end Manifold
