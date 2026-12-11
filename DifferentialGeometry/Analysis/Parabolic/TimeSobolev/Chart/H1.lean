module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Curve.Partition
public import DifferentialGeometry.Topology.Manifold.CurveChart.Subdivision
public import DifferentialGeometry.Topology.UniformConvergence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {M : Type*} [TopologicalSpace M]

omit [CompleteSpace E] in
theorem chartCoord_contDiff
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    (p : M) {T : ℝ} (gamma : ℝ → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 gamma (Icc (0 : ℝ) T))
    (hsrc : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H p).source) :
    ContDiffOn ℝ 1 ((extChartAt I p) ∘ gamma) (Icc (0 : ℝ) T) := by
  apply contMDiffOn_iff_contDiffOn.mp
  exact (contMDiffOn_extChartAt (I := I) (n := 1) (x := p)).comp hgamma hsrc

noncomputable def chartTimeH1
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    {T : ℝ} (hT : 0 ≤ T) (p : M) (gamma : ℝ → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 gamma (Icc (0 : ℝ) T))
    (hsrc : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H p).source) : timeH1 E T :=
  timeH1.ofContDiffOn hT ((extChartAt I p) ∘ gamma)
    (chartCoord_contDiff I p gamma hgamma hsrc)

theorem chartTimeH1_toFun
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    {T : ℝ} (hT : 0 ≤ T) (p : M) (gamma : ℝ → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 gamma (Icc (0 : ℝ) T))
    (hsrc : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H p).source) :
    EqOn (chartTimeH1 I hT p gamma hgamma hsrc).toFun
      ((extChartAt I p) ∘ gamma) (Icc (0 : ℝ) T) := by
  exact timeH1.toFun_ofContDiffOn hT ((extChartAt I p) ∘ gamma)
    (chartCoord_contDiff I p gamma hgamma hsrc)

omit [CompleteSpace E] in
theorem chartTimeH1_deriv
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    {T : ℝ} (hT : 0 ≤ T) (p : M) (gamma : ℝ → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 gamma (Icc (0 : ℝ) T))
    (hsrc : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H p).source) :
    (chartTimeH1 I hT p gamma hgamma hsrc).deriv
      =ᵐ[timeMeasure T] _root_.deriv ((extChartAt I p) ∘ gamma) := by
  exact timeH1.deriv_ofContDiffOn hT ((extChartAt I p) ∘ gamma)
    (chartCoord_contDiff I p gamma hgamma hsrc)

omit [CompleteSpace E] in
theorem curve_cont_of_h1
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) {R a b : ℝ} (alpha : ℝ → M) (u : timeH1 E R)
    (ha : 0 ≤ a) (hbR : b ≤ R)
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun ((extChartAt I p) ∘ alpha) (Icc a b)) :
    ContinuousOn alpha (Icc a b) := by
  have hu : ContinuousOn u.toFun (Icc a b) :=
    u.continuousOn_toFun.mono fun s hs ↦
      ⟨ha.trans hs.1, hs.2.trans hbR⟩
  have hmaps : MapsTo u.toFun (Icc a b) (extChartAt I p).target := by
    intro s hs
    rw [hrep hs]
    apply (extChartAt I p).map_source
    rw [extChartAt_source]
    exact hsrc hs
  have hcont : ContinuousOn ((extChartAt I p).symm ∘ u.toFun) (Icc a b) :=
    (continuousOn_extChartAt_symm p).comp hu hmaps
  refine hcont.congr ?_
  intro s hs
  rw [Function.comp_apply, hrep hs]
  simpa only [Function.comp_apply] using ((extChartAt I p).left_inv (by
    rw [extChartAt_source]
    exact hsrc hs)).symm

omit [CompleteSpace E] in
theorem curve_cont_local
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) {a b : ℝ} (alpha : ℝ → M) (u : timeH1 E (b - a))
    (hab : a ≤ b)
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun (fun r ↦ extChartAt I p (alpha (a + r)))
      (Icc (0 : ℝ) (b - a))) :
    ContinuousOn alpha (Icc a b) := by
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hmaps : MapsTo u.toFun (Icc (0 : ℝ) (b - a))
      (extChartAt I p).target := by
    intro r hr
    rw [hrep hr]
    apply (extChartAt I p).map_source
    rw [extChartAt_source]
    exact hsrc ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩
  have hshift : ContinuousOn (fun r ↦ alpha (a + r))
      (Icc (0 : ℝ) (b - a)) := by
    have hcont : ContinuousOn ((extChartAt I p).symm ∘ u.toFun)
        (Icc (0 : ℝ) (b - a)) :=
      (continuousOn_extChartAt_symm p).comp u.continuousOn_toFun hmaps
    refine hcont.congr ?_
    intro r hr
    rw [Function.comp_apply, hrep hr]
    simpa only using ((extChartAt I p).left_inv (by
      rw [extChartAt_source]
      exact hsrc ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2]⟩)).symm
  have hsub : MapsTo (fun s : ℝ ↦ s - a) (Icc a b)
      (Icc (0 : ℝ) (b - a)) := by
    intro s hs
    exact ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 a⟩
  have hcomp := hshift.comp
    (continuous_id.sub continuous_const).continuousOn hsub
  refine hcomp.congr ?_
  intro s _hs
  simp only [Function.comp_apply, Pi.sub_apply, id_eq]
  congr 1
  ring

theorem curve_mdiff_local
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    (p : M) {a b : ℝ} (alpha : ℝ → M) (u : timeH1 E (b - a))
    (hab : a ≤ b)
    (hsrc : MapsTo alpha (Icc a b) (chartAt H p).source)
    (hrep : EqOn u.toFun (fun r ↦ extChartAt I p (alpha (a + r)))
      (Icc (0 : ℝ) (b - a))) :
    ∀ᵐ r ∂(timeMeasure (b - a)), MDifferentiableAt 𝓘(ℝ, ℝ) I alpha (a + r) := by
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hmem : ∀ᵐ r ∂(timeMeasure (b - a)), r ∈ Ioo (0 : ℝ) (b - a) := by
    unfold timeMeasure
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [u.ae_hasDerivWithinAt_toFun, hmem] with r hur hr
  have hrIcc : r ∈ Icc (0 : ℝ) (b - a) := ⟨le_of_lt hr.1, le_of_lt hr.2⟩
  have hIcc : Icc (0 : ℝ) (b - a) ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have hur' : HasDerivAt u.toFun (u.deriv r) r := hur.hasDerivAt hIcc
  have hsrc_r : alpha (a + r) ∈ (chartAt H p).source := by
    apply hsrc
    constructor
    · linarith [hr.1]
    · linarith [hr.2]
  have htar : u.toFun r ∈ (extChartAt I p).target := by
    rw [hrep hrIcc]
    exact (extChartAt I p).map_source (by
      rw [extChartAt_source]
      exact hsrc_r)
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u.toFun r := by
    rw [mdifferentiableAt_iff_differentiableAt]
    exact hur'.differentiableAt
  have hshift : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ alpha (a + s)) r := by
    have hpre : u.toFun ⁻¹' range I ∈ 𝓝 r :=
      Filter.mem_of_superset
        (Filter.mem_of_superset (y := u.toFun ⁻¹' (extChartAt I p).target) hIcc fun s hs ↦ by
          change u.toFun s ∈ (extChartAt I p).target
          rw [hrep hs]
          exact (extChartAt I p).map_source (by
            rw [extChartAt_source]
            apply hsrc
            constructor
            · linarith [hs.1]
            · linarith [hs.2]))
        fun _ hy ↦ extChartAt_target_subset_range p hy
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) I ((extChartAt I p).symm ∘ u.toFun) r :=
      mdifferentiableWithinAt_univ.mp
        (MDifferentiableWithinAt.comp_of_preimage_mem_nhdsWithin (x := r)
          (f := u.toFun) (s := Set.univ) (mdifferentiableWithinAt_extChartAt_symm htar)
          hu.mdifferentiableWithinAt (by simpa using hpre))
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hIcc] with s hs
    rw [Function.comp_apply, hrep hs]
    exact ((extChartAt I p).left_inv (by
      rw [extChartAt_source]
      apply hsrc
      constructor
      · linarith [hs.1]
      · linarith [hs.2])).symm
  have hsub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ ↦ s - a) (a + r) := by
    rw [mdifferentiableAt_iff_differentiableAt]
    exact (hasDerivAt_id (a + r)).sub_const a |>.differentiableAt
  have hback : MDifferentiableAt 𝓘(ℝ, ℝ) I
      ((fun s ↦ alpha (a + s)) ∘ fun s : ℝ ↦ s - a) (a + r) :=
    MDifferentiableAt.comp_of_eq (x := a + r) (f := fun s : ℝ ↦ s - a) hshift hsub (by ring)
  apply hback.congr_of_eventuallyEq
  filter_upwards with s
  simp only [Function.comp_apply]
  congr 1
  ring

theorem chartH1_overlap
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    {T : ℝ} (p q : M) (gamma : ℝ → M) (u v : timeH1 E T)
    (hp : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H p).source)
    (hq : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H q).source)
    (hup : EqOn u.toFun ((extChartAt I p) ∘ gamma) (Icc (0 : ℝ) T))
    (huq : EqOn v.toFun ((extChartAt I q) ∘ gamma) (Icc (0 : ℝ) T)) :
    v.deriv =ᵐ[timeMeasure T]
      fun t ↦ tangentCoordChange I p q (gamma t) (u.deriv t) := by
  apply timeH1.chain_ae (f := (extChartAt I q) ∘ (extChartAt I p).symm)
    (s := range I) u v (fun t ↦ tangentCoordChange I p q (gamma t))
  · intro t ht
    have hpsrc : gamma t ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact hp ht
    have hqsrc : gamma t ∈ (extChartAt I q).source := by
      rw [extChartAt_source]
      exact hq ht
    have hderiv := hasFDerivWithinAt_tangentCoordChange (I := I)
      (show gamma t ∈ (extChartAt I p).source ∩ (extChartAt I q).source from
        ⟨hpsrc, hqsrc⟩)
    simpa only [hup ht, Function.comp_apply] using hderiv
  · intro t ht
    rw [hup ht]
    exact extChartAt_target_subset_range p
      ((extChartAt I p).map_source (by
        rw [extChartAt_source]
        exact hp ht))
  · intro t ht
    have hpsrc : gamma t ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact hp ht
    rw [huq ht]
    simp only [Function.comp_apply]
    rw [hup ht]
    simp only [Function.comp_apply]
    rw [(extChartAt I p).left_inv hpsrc]

theorem chartH1_overlap_c1
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    {T : ℝ} (hT : 0 ≤ T) (p q : M) (gamma : ℝ → M)
    (hgamma : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 gamma
      (Icc (0 : ℝ) T))
    (hp : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H p).source)
    (hq : MapsTo gamma (Icc (0 : ℝ) T) (chartAt H q).source) :
    (chartTimeH1 I hT q gamma hgamma hq).deriv =ᵐ[timeMeasure T]
      fun t ↦ tangentCoordChange I p q (gamma t)
        ((chartTimeH1 I hT p gamma hgamma hp).deriv t) :=
  chartH1_overlap I p q gamma
    (chartTimeH1 I hT p gamma hgamma hp)
    (chartTimeH1 I hT q gamma hgamma hq) hp hq
    (chartTimeH1_toFun I hT p gamma hgamma hp)
    (chartTimeH1_toFun I hT q gamma hgamma hq)

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [UniformSpace M] [ChartedSpace H M]

theorem exists_compact_chart_buffers
    {m : Nat} (p : Fin m → M) (L : Fin m → Real)
    (u : (i : Fin m) → timeH1 E (L i))
    (htar : ∀ i (r : Icc (0 : Real) (L i)),
      (u i).toFun r.1 ∈ (extChartAt I (p i)).target) :
    ∃ K : Fin m → Set E,
      (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ (extChartAt I (p i)).target) ∧
      (∀ i (r : Icc (0 : Real) (L i)),
        (u i).toFun r.1 ∈ interior (K i)) := by
  classical
  have hchoice (i : Fin m) : ∃ K : Set E,
      IsCompact K ∧ IsClosed K ∧
      (u i).toFun '' Icc (0 : Real) (L i) ⊆ interior K ∧
      K ⊆ (extChartAt I (p i)).target := by
    apply exists_compact_closed_between
    · exact isCompact_Icc.image_of_continuousOn (u i).continuousOn_toFun
    · exact isOpen_extChartAt_target (I := I) (p i)
    · rintro _ ⟨r, hr, rfl⟩
      exact htar i ⟨r, hr⟩
  choose K hKc _ hinto hKtar using hchoice
  refine ⟨K, hKc, hKtar, ?_⟩
  intro i r
  exact hinto i ⟨r.1, r.2, rfl⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [UniformSpace M] [ChartedSpace H M]

theorem exists_chartH1_coordinates_with_compact_range_of_tendstoUniformly
    [IsManifold I ∞ M] [I.Boundaryless]
    (a b : Real) {m : ℕ} (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a) (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (Kman : Fin m → Set M)
    (hKc : ∀ i, IsCompact (Kman i))
    (hKsrc : ∀ i, Kman i ⊆ (chartAt H (p i)).source)
    (gamma : Real → M) (hgamma : ContinuousOn gamma (Icc a b))
    (hgammaK : ∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
      (interior (Kman i)))
    (alpha : ℕ → Real → M)
    (halpha : ∀ n, ContMDiffOn 𝓘(Real, Real) I 1 (alpha n) (Icc a b))
    (huniform : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha n s.1) (fun s ↦ gamma s.1) atTop) :
    ∃ (N : ℕ) (Kcoord : Fin m → Set E)
      (u : (i : Fin m) → ℕ → timeH1 E (partitionIntervalLength t i)),
      (∀ i, IsCompact (Kcoord i)) ∧
      (∀ i, Kcoord i ⊆ interior (extChartAt I (p i)).target) ∧
      (∀ i n, MapsTo (alpha (n + N)) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      (∀ i n, EqOn (u i n).toFun
        (fun r ↦ extChartAt I (p i) (alpha (n + N) (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)),
        (u i n).toFun r.1 ∈ Kcoord i) := by
  classical
  have hab : a ≤ b := by
    rw [← ht0, ← htlast]
    exact htmono (Fin.zero_le _)
  have hseg (i : Fin m) : t i.castSucc ≤ t i.succ :=
    htmono Fin.castSucc_lt_succ.le
  have hleft (i : Fin m) : a ≤ t i.castSucc := by
    rw [← ht0]
    exact htmono (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ b := by
    rw [← htlast]
    exact htmono (Fin.le_last _)
  have hpieceSub (i : Fin m) :
      Icc (t i.castSucc) (t i.succ) ⊆ Icc a b :=
    Icc_subset_Icc (hleft i) (hright i)
  have hconv (i : Fin m) : TendstoUniformly
      (fun n (s : Icc (t i.castSucc) (t i.succ)) ↦ alpha n s.1)
      (fun s ↦ gamma s.1) atTop := by
    let incl : Icc (t i.castSucc) (t i.succ) → Icc a b :=
      fun s ↦ ⟨s.1, hpieceSub i s.2⟩
    with_unfolding_all exact huniform.comp incl
  have hevent (i : Fin m) : ∀ᶠ n in atTop,
      MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (interior (Kman i)) := by
    have hgammaCont : Continuous
        (fun s : Icc (t i.castSucc) (t i.succ) ↦ gamma s.1) :=
      (hgamma.mono (hpieceSub i)).domRestrict
    have hmap : MapsTo
        (fun s : Icc (t i.castSucc) (t i.succ) ↦ gamma s.1) univ
        (interior (Kman i)) := by
      intro s _
      exact hgammaK i s.2
    have hev := DifferentialGeometry.eventually_mapsTo_of_tendstoUniformly
      (hconv i) isCompact_univ hgammaCont.continuousOn isOpen_interior hmap
    filter_upwards [hev] with n hn
    intro s hs
    exact hn (mem_univ (⟨s, hs⟩ : Icc (t i.castSucc) (t i.succ)))
  have hall : ∀ᶠ n in atTop, ∀ i, MapsTo (alpha n)
      (Icc (t i.castSucc) (t i.succ)) (interior (Kman i)) :=
    Filter.eventually_all.mpr hevent
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  have htail (i : Fin m) (n : ℕ) : MapsTo (alpha (n + N))
      (Icc (t i.castSucc) (t i.succ)) (interior (Kman i)) :=
    hN (n + N) (Nat.le_add_left N n) i
  let Kcoord : Fin m → Set E := fun i ↦ extChartAt I (p i) '' Kman i
  have hKcoordC (i : Fin m) : IsCompact (Kcoord i) :=
    (hKc i).image_of_continuousOn
      ((continuousOn_extChartAt (I := I) (p i)).mono (by
        simpa only [extChartAt_source] using hKsrc i))
  have hKcoordChart (i : Fin m) :
      Kcoord i ⊆ interior (extChartAt I (p i)).target := by
    rw [interior_eq_iff_isOpen.mpr (isOpen_extChartAt_target (I := I) (p i))]
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I (p i)).map_source (by
      rw [extChartAt_source]
      exact hKsrc i hx)
  have hsrc (i : Fin m) (n : ℕ) : MapsTo (alpha (n + N))
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source :=
    (htail i n).mono_right (interior_subset.trans (hKsrc i))
  have hshift (i : Fin m) : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i)) (Icc a b) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hleft i, hr.1], by linarith [hr.2, hright i]⟩
  have hshiftPiece (i : Fin m) : MapsTo (fun r : Real ↦ t i.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t i)) (Icc (t i.castSucc) (t i.succ)) := by
    intro r hr
    change r ∈ Icc (0 : Real) (t i.succ - t i.castSucc) at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hlocalMD (i : Fin m) (n : ℕ) : ContMDiffOn 𝓘(Real, Real) I 1
      (fun r : Real ↦ alpha (n + N) (t i.castSucc + r))
      (Icc (0 : Real) (partitionIntervalLength t i)) :=
    (halpha (n + N)).comp
      (contMDiffOn_iff_contDiffOn.mpr (contDiff_const.add contDiff_id).contDiffOn) (hshift i)
  have hlocalSource (i : Fin m) (n : ℕ) : MapsTo
      (fun r : Real ↦ alpha (n + N) (t i.castSucc + r))
      (Icc (0 : Real) (partitionIntervalLength t i)) (chartAt H (p i)).source :=
    (hsrc i n).comp (hshiftPiece i)
  let u : (i : Fin m) → ℕ → timeH1 E (partitionIntervalLength t i) := fun i n ↦
    chartTimeH1 I (sub_nonneg.mpr (hseg i)) (p i)
      (fun r ↦ alpha (n + N) (t i.castSucc + r))
      (hlocalMD i n) (hlocalSource i n)
  have hrep (i : Fin m) (n : ℕ) : EqOn (u i n).toFun
      (fun r ↦ extChartAt I (p i) (alpha (n + N) (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    with_unfolding_all
      exact chartTimeH1_toFun I (sub_nonneg.mpr (hseg i)) (p i)
        (fun r ↦ alpha (n + N) (t i.castSucc + r))
        (hlocalMD i n) (hlocalSource i n)
  refine ⟨N, Kcoord, u, hKcoordC, hKcoordChart, hsrc, hrep, ?_⟩
  intro i n r
  rw [hrep i n r.2]
  refine ⟨alpha (n + N) (t i.castSucc + r.1), ?_, rfl⟩
  exact interior_subset (htail i n (hshiftPiece i r.2))

theorem exists_chartH1_join
    [IsManifold I ∞ M]
    (a c b : Real) (hac : a < c) (hcb : c < b)
    (gamma0 gamma1 : Real → M)
    (hgamma0 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma0
      (Icc a c))
    (hgamma1 : ContMDiffOn (modelWithCornersSelf Real Real) I 1 gamma1
      (Icc c b))
    (hnode : gamma0 c = gamma1 c) :
    ∃ (gamma : Real → M) (m : Nat) (t : Fin (m + 1) → Real)
      (p : Fin m → M) (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      EqOn gamma gamma0 (Icc a c) ∧
      EqOn gamma gamma1 (Icc c b) ∧
      Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∃ q, t q = c) ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) := by
  classical
  obtain ⟨s0, hs00, hs0mono, ⟨m0, hs0last⟩, hp0⟩ :=
    DifferentialGeometry.Topology.Manifold.CurveChart.exists_chart_subdivision (H := H) hac.le
      hgamma0.continuousOn
  obtain ⟨s1, hs10, hs1mono, ⟨m1, hs1last⟩, hp1⟩ :=
    DifferentialGeometry.Topology.Manifold.CurveChart.exists_chart_subdivision (H := H) hcb.le
      hgamma1.continuousOn
  let t0 : Fin (m0 + 1) → Real := fun i ↦ s0 i
  let t1 : Fin (m1 + 1) → Real := fun i ↦ s1 i
  have ht00 : t0 0 = a := by
    simpa only [t0, Fin.val_zero] using congrArg Subtype.val hs00
  have ht0last : t0 (Fin.last m0) = c := by
    simpa only [t0, Fin.val_last] using congrArg Subtype.val (hs0last m0 le_rfl)
  have ht10 : t1 0 = c := by
    simpa only [t1, Fin.val_zero] using congrArg Subtype.val hs10
  have ht1last : t1 (Fin.last m1) = b := by
    simpa only [t1, Fin.val_last] using congrArg Subtype.val (hs1last m1 le_rfl)
  let p0 : Fin m0 → M := fun i ↦ Classical.choose (hp0 i)
  let p1 : Fin m1 → M := fun i ↦ Classical.choose (hp1 i)
  have hsrc0 (i : Fin m0) : MapsTo gamma0
      (Icc (t0 i.castSucc) (t0 i.succ)) (chartAt H (p0 i)).source := by
    simpa only [p0, t0, Fin.val_castSucc, Fin.val_succ] using
      Classical.choose_spec (hp0 i)
  have hsrc1 (i : Fin m1) : MapsTo gamma1
      (Icc (t1 i.castSucc) (t1 i.succ)) (chartAt H (p1 i)).source := by
    simpa only [p1, t1, Fin.val_castSucc, Fin.val_succ] using
      Classical.choose_spec (hp1 i)
  let gamma : Real → M := Set.piecewise (Iic c) gamma0 gamma1
  have hgamma0_eq : EqOn gamma gamma0 (Icc a c) := by
    intro s hs
    exact (Iic c).piecewise_eq_of_mem gamma0 gamma1 (mem_Iic.mpr hs.2)
  have hgamma1_eq : EqOn gamma gamma1 (Icc c b) := by
    intro s hs
    by_cases hsc : s = c
    · subst s
      simpa only [gamma, Set.piecewise, Set.mem_Iic, ite_eq_left le_rfl] using hnode
    · exact (Iic c).piecewise_eq_of_notMem gamma0 gamma1 (by
        rw [mem_Iic]
        exact not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hsc)))
  let ta : Fin ((m0 + 1) + (m1 + 1)) → Real := Fin.append t0 t1
  let t : Fin ((m0 + 1 + m1) + 1) → Real :=
    fun i ↦ ta ⟨i.1, by omega⟩
  have ht_left (i : Fin ((m0 + 1 + m1) + 1)) (hi : i.1 < m0 + 1) :
      t i = t0 ⟨i.1, hi⟩ := by
    let i0 : Fin (m0 + 1) := ⟨i.1, hi⟩
    have heq : (⟨i.1, by omega⟩ : Fin ((m0 + 1) + (m1 + 1))) =
        Fin.castAdd (m1 + 1) i0 := by
      apply Fin.ext
      rfl
    change Fin.append t0 t1 ⟨i.1, by omega⟩ = t0 i0
    rw [heq, Fin.append_left]
  have ht_right (i : Fin ((m0 + 1 + m1) + 1))
      (hi : m0 + 1 ≤ i.1) :
      t i = t1 ⟨i.1 - (m0 + 1), by omega⟩ := by
    let i1 : Fin (m1 + 1) := ⟨i.1 - (m0 + 1), by omega⟩
    have heq : (⟨i.1, by omega⟩ : Fin ((m0 + 1) + (m1 + 1))) =
        Fin.natAdd (m0 + 1) i1 := by
      apply Fin.ext
      simp only [i1, Fin.natAdd, Fin.val_mk]
      omega
    change Fin.append t0 t1 ⟨i.1, by omega⟩ = t1 i1
    rw [heq, Fin.append_right]
  have htmono : Monotone t := by
    intro i j hij
    rcases lt_or_ge i.1 (m0 + 1) with hi | hi
    · rcases lt_or_ge j.1 (m0 + 1) with hj | hj
      · let i0 : Fin (m0 + 1) := ⟨i.1, hi⟩
        let j0 : Fin (m0 + 1) := ⟨j.1, hj⟩
        have hij0 : i0 ≤ j0 := by
          change i.1 ≤ j.1
          exact hij
        rw [ht_left i hi, ht_left j hj]
        exact hs0mono hij0
      · let i0 : Fin (m0 + 1) := ⟨i.1, hi⟩
        let j1 : Fin (m1 + 1) := ⟨j.1 - (m0 + 1), by omega⟩
        calc
          t i = t0 i0 := ht_left i hi
          _ ≤ t0 (Fin.last m0) := hs0mono (Fin.le_last _)
          _ = t1 0 := ht0last.trans ht10.symm
          _ ≤ t1 j1 := hs1mono (Fin.zero_le _)
          _ = t j := (ht_right j hj).symm
    · have hj : m0 + 1 ≤ j.1 := Nat.le_trans hi hij
      let i1 : Fin (m1 + 1) := ⟨i.1 - (m0 + 1), by omega⟩
      let j1 : Fin (m1 + 1) := ⟨j.1 - (m0 + 1), by omega⟩
      have hij1 : i1 ≤ j1 := by
        change i.1 - (m0 + 1) ≤ j.1 - (m0 + 1)
        exact Nat.sub_le_sub_right hij _
      rw [ht_right i hi, ht_right j hj]
      exact hs1mono hij1
  let p : Fin (m0 + 1 + m1) → M := Fin.addCases
    (fun i ↦ if hi : i.1 < m0 then p0 ⟨i.1, hi⟩ else gamma0 c) p1
  have hlen0 (i0 : Fin (m0 + 1)) (hi : i0.1 < m0) :
      partitionIntervalLength t (Fin.castAdd m1 i0) = partitionIntervalLength t0 ⟨i0.1, hi⟩ := by
    have hs : (Fin.castAdd m1 i0).castSucc.1 < m0 + 1 := by
      simp only [Fin.val_castSucc, Fin.val_castAdd]
      omega
    have he : (Fin.castAdd m1 i0).succ.1 < m0 + 1 := by
      simp only [Fin.val_succ, Fin.val_castAdd]
      omega
    simp only [partitionIntervalLength]
    rw [ht_left _ he, ht_left _ hs]
    rfl
  have hlenMid : partitionIntervalLength t (Fin.castAdd m1 (Fin.last m0)) = 0 := by
    have hs : (Fin.castAdd m1 (Fin.last m0)).castSucc.1 < m0 + 1 := by
      simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_last]
      omega
    have he : m0 + 1 ≤ (Fin.castAdd m1 (Fin.last m0)).succ.1 := by
      simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_last]
      exact le_rfl
    simp only [partitionIntervalLength]
    rw [ht_left _ hs, ht_right _ he]
    have hleft : (⟨(Fin.castAdd m1 (Fin.last m0)).castSucc.1, hs⟩ :
        Fin (m0 + 1)) = Fin.last m0 := by
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.val_castAdd]
    have hright : (⟨(Fin.castAdd m1 (Fin.last m0)).succ.1 - (m0 + 1),
        by omega⟩ : Fin (m1 + 1)) = 0 := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_last, Fin.val_zero]
      omega
    rw [hleft, hright, ht0last, ht10, sub_self]
  have hlen1 (i : Fin m1) :
      partitionIntervalLength t (Fin.natAdd (m0 + 1) i) = partitionIntervalLength t1 i := by
    have hs : m0 + 1 ≤ (Fin.natAdd (m0 + 1) i).castSucc.1 := by
      simp only [Fin.val_castSucc, Fin.val_natAdd]
      omega
    have he : m0 + 1 ≤ (Fin.natAdd (m0 + 1) i).succ.1 := by
      simp only [Fin.val_succ, Fin.val_natAdd]
      omega
    simp only [partitionIntervalLength]
    rw [ht_right _ he, ht_right _ hs]
    congr 2 <;> apply Fin.ext <;>
      simp only [Fin.val_succ, Fin.val_natAdd, Fin.val_castSucc] <;> omega
  have ht0mem (i : Fin (m0 + 1)) : t0 i ∈ Icc a c := by
    simpa only [t0] using (s0 i.1).2
  have ht1mem (i : Fin (m1 + 1)) : t1 i ∈ Icc c b := by
    simpa only [t1] using (s1 i.1).2
  have toFun_cast {x y : Real} (hxy : x = y) (v : timeH1 E y) :
      ((hxy.symm ▸ v : timeH1 E x).toFun) = v.toFun := by
    subst y
    rfl
  have hlen0_nonneg (j : Fin m0) : 0 ≤ partitionIntervalLength t0 j := by
    exact sub_nonneg.mpr (hs0mono (Fin.castSucc_le_succ j))
  have hshift0 (j : Fin m0) : MapsTo
      (fun r : Real ↦ t0 j.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t0 j)) (Icc a c) := by
    intro r hr
    have hr' : r ≤ t0 j.succ - t0 j.castSucc := by
      simpa only [partitionIntervalLength] using hr.2
    exact ⟨(ht0mem j.castSucc).1.trans (le_add_of_nonneg_right hr.1),
      (by linarith [(ht0mem j.succ).2, hr'])⟩
  have hshift0_segment (j : Fin m0) : MapsTo
      (fun r : Real ↦ t0 j.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t0 j))
      (Icc (t0 j.castSucc) (t0 j.succ)) := by
    intro r hr
    have hr' : r ≤ t0 j.succ - t0 j.castSucc := by
      simpa only [partitionIntervalLength] using hr.2
    exact ⟨le_add_of_nonneg_right hr.1, by linarith⟩
  have hmd0 (j : Fin m0) : ContMDiffOn
      (modelWithCornersSelf Real Real) I 1
      (fun r : Real ↦ gamma0 (t0 j.castSucc + r))
      (Icc (0 : Real) (partitionIntervalLength t0 j)) :=
    hgamma0.comp (contMDiffOn_iff_contDiffOn.mpr (contDiff_const.add contDiff_id).contDiffOn) (hshift0 j)
  have hsrc0_shift (j : Fin m0) : MapsTo
      (fun r : Real ↦ gamma0 (t0 j.castSucc + r))
      (Icc (0 : Real) (partitionIntervalLength t0 j)) (chartAt H (p0 j)).source :=
    (hsrc0 j).comp (hshift0_segment j)
  let v0 (j : Fin m0) : timeH1 E (partitionIntervalLength t0 j) :=
    chartTimeH1 I (hlen0_nonneg j) (p0 j)
      (fun r ↦ gamma0 (t0 j.castSucc + r))
      (hmd0 j) (hsrc0_shift j)
  have hv0 (j : Fin m0) : EqOn (v0 j).toFun
      (fun r ↦ extChartAt I (p0 j) (gamma0 (t0 j.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t0 j)) := by
    intro r hr
    exact chartTimeH1_toFun I (hlen0_nonneg j) (p0 j)
      (fun r ↦ gamma0 (t0 j.castSucc + r)) (hmd0 j) (hsrc0_shift j) hr
  let vMid : timeH1 E 0 :=
    chartTimeH1 I (by norm_num) (gamma0 c) (fun _ ↦ gamma0 c)
      contMDiff_const.contMDiffOn (by
        intro _ _
        exact mem_chart_source H (gamma0 c))
  have hvMid : EqOn vMid.toFun
      (fun _ ↦ extChartAt I (gamma0 c) (gamma0 c)) (Icc (0 : Real) 0) := by
    intro r hr
    exact chartTimeH1_toFun I (by norm_num) (gamma0 c) (fun _ ↦ gamma0 c)
      contMDiff_const.contMDiffOn (by
        intro _ _
        exact mem_chart_source H (gamma0 c)) hr
  have hlen1_nonneg (j : Fin m1) : 0 ≤ partitionIntervalLength t1 j := by
    exact sub_nonneg.mpr (hs1mono (Fin.castSucc_le_succ j))
  have hshift1 (j : Fin m1) : MapsTo
      (fun r : Real ↦ t1 j.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t1 j)) (Icc c b) := by
    intro r hr
    have hr' : r ≤ t1 j.succ - t1 j.castSucc := by
      simpa only [partitionIntervalLength] using hr.2
    exact ⟨(ht1mem j.castSucc).1.trans (le_add_of_nonneg_right hr.1),
      (by linarith [(ht1mem j.succ).2, hr'])⟩
  have hshift1_segment (j : Fin m1) : MapsTo
      (fun r : Real ↦ t1 j.castSucc + r)
      (Icc (0 : Real) (partitionIntervalLength t1 j))
      (Icc (t1 j.castSucc) (t1 j.succ)) := by
    intro r hr
    have hr' : r ≤ t1 j.succ - t1 j.castSucc := by
      simpa only [partitionIntervalLength] using hr.2
    exact ⟨le_add_of_nonneg_right hr.1, by linarith⟩
  have hmd1 (j : Fin m1) : ContMDiffOn
      (modelWithCornersSelf Real Real) I 1
      (fun r : Real ↦ gamma1 (t1 j.castSucc + r))
      (Icc (0 : Real) (partitionIntervalLength t1 j)) :=
    hgamma1.comp (contMDiffOn_iff_contDiffOn.mpr (contDiff_const.add contDiff_id).contDiffOn) (hshift1 j)
  have hsrc1_shift (j : Fin m1) : MapsTo
      (fun r : Real ↦ gamma1 (t1 j.castSucc + r))
      (Icc (0 : Real) (partitionIntervalLength t1 j)) (chartAt H (p1 j)).source :=
    (hsrc1 j).comp (hshift1_segment j)
  let v1 (j : Fin m1) : timeH1 E (partitionIntervalLength t1 j) :=
    chartTimeH1 I (hlen1_nonneg j) (p1 j)
      (fun r ↦ gamma1 (t1 j.castSucc + r))
      (hmd1 j) (hsrc1_shift j)
  have hv1 (j : Fin m1) : EqOn (v1 j).toFun
      (fun r ↦ extChartAt I (p1 j) (gamma1 (t1 j.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t1 j)) := by
    intro r hr
    exact chartTimeH1_toFun I (hlen1_nonneg j) (p1 j)
      (fun r ↦ gamma1 (t1 j.castSucc + r)) (hmd1 j) (hsrc1_shift j) hr
  have hlast0 (i0 : Fin (m0 + 1)) (hi : ¬ i0.1 < m0) :
      i0 = Fin.last m0 := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  have hlenMid0 (i0 : Fin (m0 + 1)) (hi : ¬ i0.1 < m0) :
      partitionIntervalLength t (Fin.castAdd m1 i0) = 0 := by
    simpa only [hlast0 i0 hi] using hlenMid
  let u : (i : Fin (m0 + 1 + m1)) → timeH1 E (partitionIntervalLength t i) := Fin.addCases
    (fun i0 ↦ if hi : i0.1 < m0 then
      (hlen0 i0 hi).symm ▸ v0 ⟨i0.1, hi⟩
      else
      (hlenMid0 i0 hi).symm ▸ vMid)
    (fun i1 ↦ (hlen1 i1).symm ▸ v1 i1)
  refine ⟨gamma, m0 + 1 + m1, t, p, u, hgamma0_eq, hgamma1_eq, htmono, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht_left 0 (by simp)]
    exact ht00
  · rw [ht_right (Fin.last (m0 + 1 + m1)) (by
      simp only [Fin.val_last]
      omega)]
    convert ht1last using 1
    apply congrArg t1
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  · refine ⟨Fin.castAdd (m1 + 1) (Fin.last m0), ?_⟩
    rw [ht_left _ (by
      simp only [Fin.val_castAdd, Fin.val_last]
      omega)]
    exact ht0last
  · intro i
    refine Fin.addCases (fun i0 ↦ ?_) (fun i1 ↦ ?_) i
    · by_cases hi : i0.1 < m0
      · let j : Fin m0 := ⟨i0.1, hi⟩
        have hseg : Icc (t (Fin.castAdd m1 i0).castSucc)
            (t (Fin.castAdd m1 i0).succ) = Icc (t0 j.castSucc) (t0 j.succ) := by
          apply congrArg₂ Icc
          · rw [ht_left _ (by
              simp only [Fin.val_castSucc, Fin.val_castAdd]
              omega)]
            apply congrArg t0
            apply Fin.ext
            rfl
          · rw [ht_left _ (by
              simp only [Fin.val_succ, Fin.val_castAdd]
              omega)]
            apply congrArg t0
            apply Fin.ext
            rfl
        rw [show p (Fin.castAdd m1 i0) = p0 j by
          simp only [p, Fin.addCases_left, dite_eq_left hi, j]]
        rw [hseg]
        intro s hs
        have hsac : s ∈ Icc a c := ⟨(ht0mem j.castSucc).1.trans hs.1,
          hs.2.trans (ht0mem j.succ).2⟩
        rw [hgamma0_eq hsac]
        exact hsrc0 j hs
      · have hiLast := hlast0 i0 hi
        subst i0
        simp only [p, Fin.addCases_left, dite_eq_right (by omega)]
        intro s hs
        have hstart : t (Fin.castAdd m1 (Fin.last m0)).castSucc = c := by
          rw [ht_left _ (by
            simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_last]
            omega)]
          rw [show (⟨(Fin.castAdd m1 (Fin.last m0)).castSucc.1, by
              simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_last]
              omega⟩ :
              Fin (m0 + 1)) = Fin.last m0 by
            apply Fin.ext
            rfl]
          exact ht0last
        have hend : t (Fin.castAdd m1 (Fin.last m0)).succ = c := by
          rw [ht_right _ (by
            simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_last]
            omega)]
          have hidx : (⟨(Fin.castAdd m1 (Fin.last m0)).succ.1 - (m0 + 1),
              by omega⟩ : Fin (m1 + 1)) = 0 := by
            apply Fin.ext
            simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_last, Fin.val_zero]
            omega
          rw [hidx, ht10]
        have hsC : s = c := by
          rw [hstart, hend] at hs
          exact le_antisymm hs.2 hs.1
        rw [hsC]
        rw [hgamma0_eq ⟨hac.le, le_rfl⟩]
        exact mem_chart_source H (gamma0 c)
    · have hseg : Icc (t (Fin.natAdd (m0 + 1) i1).castSucc)
          (t (Fin.natAdd (m0 + 1) i1).succ) =
          Icc (t1 i1.castSucc) (t1 i1.succ) := by
        apply congrArg₂ Icc
        · rw [ht_right _ (by
            simp only [Fin.val_castSucc, Fin.val_natAdd]
            omega)]
          apply congrArg t1
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_natAdd]
          omega
        · rw [ht_right _ (by
            simp only [Fin.val_succ, Fin.val_natAdd]
            omega)]
          apply congrArg t1
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_natAdd]
          omega
      rw [show p (Fin.natAdd (m0 + 1) i1) = p1 i1 by
        simp only [p, Fin.addCases_right]]
      rw [hseg]
      intro s hs
      have hscb : s ∈ Icc c b := ⟨(ht1mem i1.castSucc).1.trans hs.1,
        hs.2.trans (ht1mem i1.succ).2⟩
      rw [hgamma1_eq hscb]
      exact hsrc1 i1 hs
  · intro i
    refine Fin.addCases (fun i0 ↦ ?_) (fun i1 ↦ ?_) i
    · by_cases hi : i0.1 < m0
      · let j : Fin m0 := ⟨i0.1, hi⟩
        intro r hr
        have hr' : r ∈ Icc (0 : Real) (partitionIntervalLength t0 j) := by
          simpa only [hlen0 i0 hi] using hr
        have hu : u (Fin.castAdd m1 i0) =
            (hlen0 i0 hi).symm ▸ v0 j := by
          simp only [u, Fin.addCases_left, dite_eq_left hi, j]
        have hp0eq : p (Fin.castAdd m1 i0) = p0 j := by
          simp only [p, Fin.addCases_left, dite_eq_left hi, j]
        have ht0eq : t (Fin.castAdd m1 i0).castSucc = t0 j.castSucc := by
          rw [ht_left _ (by
            simp only [Fin.val_castSucc, Fin.val_castAdd]
            omega)]
          apply congrArg t0
          apply Fin.ext
          rfl
        rw [hu, toFun_cast (hlen0 i0 hi) (v0 j), hv0 j hr', hp0eq, ht0eq]
        exact congrArg (extChartAt I (p0 j))
          (hgamma0_eq (hshift0 j hr')).symm
      · have hiLast := hlast0 i0 hi
        subst i0
        intro r hr
        have hnot : ¬ (Fin.last m0).1 < m0 := by
          simp only [Fin.val_last]
          omega
        have hmid := hlenMid0 (Fin.last m0) hnot
        have hr0 : r = 0 := by
          have hrle : r ≤ 0 := by
            simpa only [hmid] using hr.2
          exact le_antisymm hrle hr.1
        subst r
        have hu : u (Fin.castAdd m1 (Fin.last m0)) = hmid.symm ▸ vMid := by
          simp only [u, Fin.addCases_left, dite_eq_right hnot]
        have hpMid : p (Fin.castAdd m1 (Fin.last m0)) = gamma0 c := by
          simp only [p, Fin.addCases_left, dite_eq_right hnot]
        have htMid : t (Fin.castAdd m1 (Fin.last m0)).castSucc = c := by
          rw [ht_left _ (by
            simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_last]
            omega)]
          rw [show (⟨(Fin.castAdd m1 (Fin.last m0)).castSucc.1, by
              simp only [Fin.val_castSucc, Fin.val_castAdd, Fin.val_last]
              omega⟩ :
              Fin (m0 + 1)) = Fin.last m0 by
            apply Fin.ext
            rfl]
          exact ht0last
        rw [hu, toFun_cast hmid vMid, hvMid ⟨le_rfl, le_rfl⟩,
          hpMid, htMid]
        simp only [add_zero]
        exact congrArg (extChartAt I (gamma0 c)) (hgamma0_eq
          ⟨hac.le, le_rfl⟩).symm
    · intro r hr
      have hr' : r ∈ Icc (0 : Real) (partitionIntervalLength t1 i1) := by
        simpa only [hlen1 i1] using hr
      have hu : u (Fin.natAdd (m0 + 1) i1) =
          (hlen1 i1).symm ▸ v1 i1 := by
        simp only [u, Fin.addCases_right]
      have hp1eq : p (Fin.natAdd (m0 + 1) i1) = p1 i1 := by
        simp only [p, Fin.addCases_right]
      have ht1eq : t (Fin.natAdd (m0 + 1) i1).castSucc = t1 i1.castSucc := by
        rw [ht_right _ (by
          simp only [Fin.val_castSucc, Fin.val_natAdd]
          omega)]
        apply congrArg t1
        apply Fin.ext
        simp only [Fin.val_castSucc, Fin.val_natAdd]
        omega
      rw [hu, toFun_cast (hlen1 i1) (v1 i1), hv1 i1 hr', hp1eq, ht1eq]
      exact congrArg (extChartAt I (p1 i1))
        (hgamma1_eq (hshift1 i1 hr')).symm

end

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry
