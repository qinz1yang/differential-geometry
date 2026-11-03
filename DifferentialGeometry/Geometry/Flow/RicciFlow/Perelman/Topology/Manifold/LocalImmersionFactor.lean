module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Analysis.Calculus.Inverse.SmoothLocalInverse

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

theorem exists_local_factor_of_isImmersionAt
    {E F H G N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
    {U V : N → M} {z W : N} (hU : ContMDiffAt I J ∞ U z)
    (hV : Manifold.IsImmersionAt I J ∞ V W) (hval : U z = V W)
    (hgerm : Filter.map U (𝓝 z) ≤ Filter.map V (𝓝 W)) :
    ∃ Φ : N → N, ContMDiffAt I I ∞ Φ z ∧ Φ z = W ∧ U =ᶠ[𝓝 z] V ∘ Φ := by
  let L : M → E := fun y => (hV.equiv.symm (hV.codChart.extend J y)).1
  let Φ : N → N := fun y => (hV.domChart.extend I).symm (L (U y))
  have hWdom : W ∈ hV.domChart.source := hV.mem_domChart_source
  have hWcod : V W ∈ hV.codChart.source := hV.mem_codChart_source
  have hWext : hV.domChart.extend I W ∈ (hV.domChart.extend I).target :=
    (hV.domChart.extend I).map_source (by simpa [OpenPartialHomeomorph.extend_source] using hWdom)
  have hleftW : (hV.domChart.extend I).symm (hV.domChart.extend I W) = W :=
    (hV.domChart.extend I).left_inv (by simpa [OpenPartialHomeomorph.extend_source] using hWdom)
  have hchartW : hV.codChart.extend J (V W) =
      hV.equiv (hV.domChart.extend I W, 0) := by
    have h := hV.writtenInCharts hWext
    simp only [Function.comp_apply] at h
    rw [hleftW] at h
    exact h
  have hΦz : Φ z = W := by
    dsimp [Φ]
    change (hV.domChart.extend I).symm
      ((hV.equiv.symm (hV.codChart.extend J (U z))).1) = W
    rw [hval, hchartW, ContinuousLinearEquiv.symm_apply_apply, hleftW]
  have hcontU : ContinuousAt U z := by
    change Filter.map U (𝓝 z) ≤ 𝓝 (U z)
    simpa [hval] using hgerm.trans hV.continuousAt
  have hLcont : ContinuousAt L (U z) := by
    have hcod : ContinuousAt (hV.codChart.extend J) (U z) := by
      rw [hval]
      exact hV.codChart.continuousAt_extend hWcod
    change ContinuousAt
      ((fun p : E × hV.complement => p.1) ∘ hV.equiv.symm ∘ hV.codChart.extend J) (U z)
    exact (continuous_fst.comp hV.equiv.symm.continuous).continuousAt.comp hcod
  have hLz : L (U z) = hV.domChart.extend I W := by
    change (hV.equiv.symm (hV.codChart.extend J (U z))).1 =
      hV.domChart.extend I W
    rw [hval, hchartW, ContinuousLinearEquiv.symm_apply_apply]
  have hcontΦ : ContinuousAt Φ z := by
    have hcharttend : Tendsto (hV.domChart.extend I).symm
        (𝓝 (hV.domChart.extend I W)) (𝓝 W) := by
      have h := (hV.domChart.continuousAt_extend_symm (I := I) hWdom).tendsto
      change Tendsto (hV.domChart.extend I).symm (𝓝 (hV.domChart.extend I W))
        (𝓝 ((hV.domChart.extend I).symm (hV.domChart.extend I W))) at h
      rwa [hleftW] at h
    have hLtend : Tendsto L (𝓝 (U z)) (𝓝 (hV.domChart.extend I W)) := by
      rw [← hLz]
      exact hLcont
    have h : Tendsto Φ (𝓝 z) (𝓝 W) := by
      simpa [Φ, Function.comp_def] using hcharttend.comp (hLtend.comp hcontU)
    simpa [ContinuousAt, hΦz] using h
  have hpre : U ⁻¹' (V '' hV.domChart.source) ∈ 𝓝 z := by
    apply hgerm
    exact Filter.mem_map.mpr (Filter.mem_of_superset
      (hV.domChart.open_source.mem_nhds hWdom) (fun x hx => mem_image_of_mem V hx))
  have hfac : U =ᶠ[𝓝 z] V ∘ Φ := by
    filter_upwards [hpre] with y hy
    rcases hy with ⟨x, hxdom, hxVU⟩
    have hxext : hV.domChart.extend I x ∈ (hV.domChart.extend I).target :=
      (hV.domChart.extend I).map_source
        (by simpa [OpenPartialHomeomorph.extend_source] using hxdom)
    have hleftx : (hV.domChart.extend I).symm (hV.domChart.extend I x) = x :=
      (hV.domChart.extend I).left_inv
        (by simpa [OpenPartialHomeomorph.extend_source] using hxdom)
    have hchartx : hV.codChart.extend J (V x) =
        hV.equiv (hV.domChart.extend I x, 0) := by
      have h := hV.writtenInCharts hxext
      simp only [Function.comp_apply] at h
      rw [hleftx] at h
      exact h
    have hΦx : Φ y = x := by
      dsimp [Φ]
      change (hV.domChart.extend I).symm
        ((hV.equiv.symm (hV.codChart.extend J (U y))).1) = x
      rw [← hxVU, hchartx, ContinuousLinearEquiv.symm_apply_apply, hleftx]
    rw [Function.comp_apply, hΦx]
    exact hxVU.symm
  have hcomp : ContMDiffAt I J ∞ (V ∘ Φ) z :=
    hU.congr_of_eventuallyEq hfac.symm
  refine ⟨Φ, ?_, hΦz, hfac⟩
  exact (ContMDiffAt.iff_comp_isImmersionAt (f := Φ) (φ := V) (x := z)
    (by simpa [hΦz] using hV)).mpr ⟨hcontΦ, hcomp⟩

end DifferentialGeometry.Topology.Manifold


namespace DifferentialGeometry.Topology.Manifold

open Set Filter Function Manifold
open scoped ContDiff Manifold

private theorem chartContDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) (p : M) :
    IsOpen (s ∩ U ⁻¹' (chartAt E p).source) ∧
      ContDiffOn ℝ ∞ (fun w => extChartAt 𝓘(ℝ, E) p (U w))
        (s ∩ U ⁻¹' (chartAt E p).source) := by
  refine ⟨hU.continuousOn.isOpen_inter_preimage hs (chartAt E p).open_source, ?_⟩
  intro z hz
  have hzU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U z := hU.contMDiffAt (hs.mem_nhds hz.1)
  exact (((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hz.2).comp z
    hzU).contDiffAt).contDiffWithinAt

private theorem chartFDerivInjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {U : ℂ → M} {z : ℂ} {p : M}
    (hz : U z ∈ (chartAt E p).source)
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U z)
    (hi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z)) :
    Injective (fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (U w)) z) := by
  have hc := contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hz
  have hDX : fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (U w)) z =
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) p) (U z)).comp
      (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
    mfderiv_eq_fderiv.symm.trans
      (mfderiv_comp z (hc.mdifferentiableAt (by simp)) (hU.mdifferentiableAt (by simp)))
  rw [hDX]
  exact (isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E))
    (show U z ∈ (extChartAt 𝓘(ℝ, E) p).source by
      simpa only [extChartAt_source] using hz)).injective.comp hi

theorem exists_local_factor_of_injective_mfderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {U V : ℂ → M} {s t : Set ℂ} (hs : IsOpen s) (ht : IsOpen t)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hV : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ V t)
    {z W : ℂ} (hz : z ∈ s) (hW : W ∈ t)
    (hVi : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) V W))
    (hval : U z = V W) (hgerm : Filter.map U (𝓝 z) ≤ Filter.map V (𝓝 W))
    {O : Set ℂ} (hO : O ∈ 𝓝 W) :
    ∃ (N : Set ℂ) (Φ : ℂ → ℂ), IsOpen N ∧ z ∈ N ∧ N ⊆ s ∧ ContDiffOn ℝ ∞ Φ N ∧ Φ z = W ∧
      MapsTo Φ N (O ∩ t) ∧ ∀ z' ∈ N, U z' = V (Φ z') := by
  set p : M := V W with hp
  obtain ⟨htV, hXV⟩ := chartContDiffOn ht hV p
  obtain ⟨hsU, hXU⟩ := chartContDiffOn hs hU p
  have hWt' : W ∈ t ∩ V ⁻¹' (chartAt E p).source := ⟨hW, mem_chart_source E p⟩
  have hzs' : z ∈ s ∩ U ⁻¹' (chartAt E p).source := ⟨hz, by
    change U z ∈ (chartAt E p).source
    rw [hval]
    exact mem_chart_source E p⟩
  have hXVi : Injective (fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E) p (V w)) W) :=
    chartFDerivInjective (mem_chart_source E p)
      (hV.contMDiffAt (ht.mem_nhds hW)) hVi
  obtain ⟨r, Ur, Vr, hUr, hXWUr, hVr, hWVr, hVrsub, hr, hleft, hrW⟩ :=
    DifferentialGeometry.Analysis.exists_smooth_local_leftInverse htV hXV hWt' hXVi
  set O'' : Set ℂ := Vr ∩ interior O with hO''
  have hO''o : IsOpen O'' := hVr.inter isOpen_interior
  have hWO'' : W ∈ O'' := ⟨hWVr, mem_interior_iff_mem_nhds.mpr hO⟩
  have himg : V '' O'' ∈ Filter.map V (𝓝 W) :=
    Filter.mem_map.mpr (Filter.mem_of_superset (hO''o.mem_nhds hWO'') (subset_preimage_image V _))
  have hpre : U ⁻¹' (V '' O'') ∈ 𝓝 z := hgerm himg
  have hXUz : extChartAt 𝓘(ℝ, E) p (U z) ∈ Ur := by rw [hval]; exact hXWUr
  have hXUcont : ContinuousAt (fun w => extChartAt 𝓘(ℝ, E) p (U w)) z :=
    hXU.continuousOn.continuousAt (hsU.mem_nhds hzs')
  have hpre2 : (fun w => extChartAt 𝓘(ℝ, E) p (U w)) ⁻¹' Ur ∈ 𝓝 z :=
    hXUcont (hUr.mem_nhds hXUz)
  have hNnhds : (s ∩ U ⁻¹' (chartAt E p).source) ∩ (U ⁻¹' (V '' O'') ∩
      (fun w => extChartAt 𝓘(ℝ, E) p (U w)) ⁻¹' Ur) ∈ 𝓝 z :=
    Filter.inter_mem (hsU.mem_nhds hzs') (Filter.inter_mem hpre hpre2)
  obtain ⟨N, hNsub, hNo, hzN⟩ := mem_nhds_iff.mp hNnhds
  let Φ : ℂ → ℂ := fun w => r (extChartAt 𝓘(ℝ, E) p (U w))
  have hfac : ∀ z' ∈ N, ∃ w ∈ O'', V w = U z' ∧ Φ z' = w := by
    intro z' hz'
    obtain ⟨w, hwO, hwU⟩ := (hNsub hz').2.1
    refine ⟨w, hwO, hwU, ?_⟩
    change r (extChartAt 𝓘(ℝ, E) p (U z')) = w
    rw [← hwU]
    exact hleft w hwO.1
  refine ⟨N, Φ, hNo, hzN, fun z' hz' => (hNsub hz').1.1, ?_, ?_, ?_, ?_⟩
  · exact hr.comp (hXU.mono fun w hw => (hNsub hw).1) (fun w hw => (hNsub hw).2.2)
  · change r (extChartAt 𝓘(ℝ, E) p (U z)) = W
    rw [hval]
    exact hrW
  · intro z' hz'
    obtain ⟨w, hwO, -, hΦ⟩ := hfac z' hz'
    rw [hΦ]
    exact ⟨interior_subset hwO.2, hVrsub hwO.1 |>.1⟩
  · intro z' hz'
    obtain ⟨w, -, hwU, hΦ⟩ := hfac z' hz'
    rw [hΦ, hwU]

end DifferentialGeometry.Topology.Manifold
