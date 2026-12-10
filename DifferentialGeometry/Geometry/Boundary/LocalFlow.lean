module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import DifferentialGeometry.Geometry.Boundary.ChartTangent
public import DifferentialGeometry.Geometry.Boundary.ModelFlow
public import DifferentialGeometry.Geometry.Boundary.Normal.Outward
public import Mathlib.Geometry.Manifold.Instances.Icc

public section

noncomputable section
open Set Filter Function Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry
open DifferentialGeometry.Geometry.Boundary.Normal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
private theorem contDiffOn_chartVectorField {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x : M) :
    ContDiffOn ℝ ∞ (fun y ↦ tangentCoordChange I ((extChartAt I x).symm y) x
      ((extChartAt I x).symm y) (v ((extChartAt I x).symm y))) (extChartAt I x).target := by
  have hh := (contMDiff_iff.mp hv).2 x (⟨x, v x⟩ : TangentBundle I M)
  apply hh.snd.mono
  intro z hz
  refine ⟨hz, ?_⟩
  simpa only [mfld_simps] using (extChartAt I x).map_target hz

set_option backward.isDefEq.respectTransparency false in
private theorem isMIntegralCurveOn_chartInverse (x : M) {v : (x : M) → TangentSpace I x} {γ : ℝ → E} {S : Set ℝ}
    (hγ : ∀ t ∈ S, HasDerivWithinAt γ
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm (γ t))
        (v ((extChartAt I x).symm (γ t)))) S t)
    (hmem : MapsTo γ S (extChartAt I x).target) :
    IsMIntegralCurveOn ((extChartAt I x).symm ∘ γ) v S := by
  intro t ht
  have hd := (hγ t ht).hasFDerivWithinAt.hasMFDerivWithinAt
  have hs := (mdifferentiableWithinAt_extChartAt_symm (hmem ht)).hasMFDerivWithinAt
  apply (hs.comp t hd (fun s hs ↦ extChartAt_target_subset_range x (hmem hs))).congr_mfderiv
  apply ContinuousLinearMap.ext
  intro a
  change ℝ at a
  have h := congrArg
    (fun L : TangentSpace I ((extChartAt I x).symm (γ t)) →L[ℝ]
      TangentSpace I ((extChartAt I x).symm (γ t)) ↦ L (v ((extChartAt I x).symm (γ t))))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (hmem ht))
  change (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I) (γ t))
    (a • mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm (γ t))
      (v ((extChartAt I x).symm (γ t)))) = a • v ((extChartAt I x).symm (γ t))
  rw [map_smul]
  exact congrArg (a • ·) h

variable [FiniteDimensional ℝ E] [hI : DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary E H I]

private theorem exists_inward_localFlow_of_model_strong
    {v : E → E} {U : Set E} {p : hI.boundaryE}
    (hU : IsOpen U) (hpU : modelBoundaryParam I p ∈ U)
    (hv : ContDiffOn ℝ ∞ v (U ∩ range I))
    (hinward : ∃ (w : hI.boundaryE) (c : ℝ), 0 < c ∧
      v (modelBoundaryParam I p) = fderiv ℝ (modelBoundaryParam I) p w + c • hI.inwardCoordE) :
    ∃ ε > 0, ∃ K : Set E, IsOpen K ∧ modelBoundaryParam I p ∈ K ∧
      ∃ O : Set E, IsOpen O ∧ modelBoundaryParam I p ∈ O ∧ O ⊆ K ∧
      ∃ Φ : E × ℝ → E,
        (∀ z ∈ K, Φ (z, 0) = z) ∧
        ContDiffOn ℝ ∞ Φ (K ×ˢ Ioo (-ε) ε) ∧
        (∀ z ∈ K ∩ range I, ∀ t ∈ Ico (0 : ℝ) ε,
          Φ (z, t) ∈ U ∩ range I ∧ HasDerivAt (fun s ↦ Φ (z, s)) (v (Φ (z, t))) t) ∧
        (∀ z ∈ K ∩ range I, ∀ t ∈ Ioo 0 ε, Φ (z, t) ∈ interior (range I)) ∧
        (∀ z ∈ O, ∀ t ∈ Icc 0 ε, Φ (z, t) ∈ K) ∧
        (∀ t ∈ Icc 0 ε, InjOn (fun z ↦ Φ (z, t)) O) ∧
        (∀ z ∈ O, ∀ s ∈ Icc 0 ε, ∀ t ∈ Icc 0 (ε - s),
          Φ (Φ (z, s), t) = Φ (z, s + t)) := by
  have hpB : modelBoundaryParam I p ∈ frontier (range I) :=
    range_modelBoundaryParam I ▸ mem_range_self p
  have hpR : modelBoundaryParam I p ∈ range I := I.isClosed_range.closure_subset hpB.1
  obtain ⟨W, hW, hpW, hWU, g, hg, hgeq⟩ :=
    exists_contDiffOn_extension_of_model I hU hpU hpB hv
  obtain ⟨A, hA, hpA, ρ, hρ, _, hρrange, hρinterior, _, hdρ⟩ :=
    exists_modelBoundary_definingFunction I p
  let D := A ∩ W
  have hD : IsOpen D := hA.inter hW
  have hder : ContinuousOn (fun z ↦ fderiv ℝ ρ z (g z)) D :=
    ((hρ.continuousOn_fderiv_of_isOpen hA (by simp)).mono inter_subset_left).clm_apply
      (hg.continuousOn.mono inter_subset_right)
  let Ω := D ∩ {z | 0 < fderiv ℝ ρ z (g z)}
  have hΩ : IsOpen Ω := hder.isOpen_inter_preimage hD isOpen_Ioi
  have hpΩ : modelBoundaryParam I p ∈ Ω := by
    refine ⟨⟨hpA, hpW⟩, ?_⟩
    obtain ⟨w, c, hc, hvc⟩ := hinward
    change 0 < fderiv ℝ ρ (modelBoundaryParam I p) (g (modelBoundaryParam I p))
    rw [hgeq ⟨hpW, hpR⟩, hvc, hdρ]
    exact hc
  obtain ⟨ε₀, hε₀, hflow⟩ := DifferentialGeometry.Analysis.ODE.Flow.exists_flow_on hΩ
    (hg.mono (fun z hz ↦ hz.1.2)) isCompact_singleton (singleton_subset_iff.mpr hpΩ)
  obtain ⟨V₀, hV₀, hpV₀, Φ, hzero₀, hΦ₀, hΦderiv₀, hΦΩ₀⟩ :=
    hflow (modelBoundaryParam I p) (mem_singleton _)
  have h0 : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨neg_neg_of_pos hε₀, hε₀⟩
  have hV₀Ω : V₀ ⊆ Ω := by
    intro z hz
    have hzΩ : Φ (z, 0) ∈ Ω := hΦΩ₀ ⟨hz, h0⟩
    simpa only [hzero₀ z hz] using hzΩ
  have hheight : ∀ z ∈ V₀, ∀ t ∈ Ioo (-ε₀) ε₀,
      HasDerivAt (fun s ↦ ρ (Φ (z, s)))
        (fderiv ℝ ρ (Φ (z, t)) (g (Φ (z, t)))) t := by
    intro z hz t ht
    have hr : DifferentiableAt ℝ ρ (Φ (z, t)) :=
      (hρ.contDiffAt (hA.mem_nhds (hΦΩ₀ ⟨hz, ht⟩).1.1)).differentiableAt (by simp)
    exact hr.hasFDerivAt.comp_hasDerivAt t (hΦderiv₀ z hz t ht)
  have hmono : ∀ z ∈ V₀, StrictMonoOn (fun t ↦ ρ (Φ (z, t))) (Ioo (-ε₀) ε₀) := by
    intro z hz
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro t ht
      exact (hheight z hz t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hheight z hz t ht).deriv]
      exact (hΦΩ₀ ⟨hz, ht⟩).2
  have hnonneg : ∀ z ∈ V₀ ∩ range I, ∀ t ∈ Ico (0 : ℝ) ε₀, 0 ≤ ρ (Φ (z, t)) := by
    intro z hz t ht
    have hstart := (hρrange z (hV₀Ω hz.1).1.1).1 hz.2
    have hle := (hmono z hz.1).monotoneOn h0
      (show t ∈ Ioo (-ε₀) ε₀ from ⟨by linarith [ht.1], ht.2⟩) ht.1
    rw [hzero₀ z hz.1] at hle
    exact hstart.trans hle
  have hflowU : ∀ z ∈ V₀ ∩ range I, ∀ t ∈ Ico (0 : ℝ) ε₀,
      Φ (z, t) ∈ U ∩ range I ∧ HasDerivAt (fun s ↦ Φ (z, s)) (v (Φ (z, t))) t := by
    intro z hz t ht
    have hWΦ : Φ (z, t) ∈ W := (hΦΩ₀ ⟨hz.1, ⟨by linarith [ht.1], ht.2⟩⟩).1.2
    have hRΦ : Φ (z, t) ∈ range I :=
      (hρrange _ (hΦΩ₀ ⟨hz.1, ⟨by linarith [ht.1], ht.2⟩⟩).1.1).2
        (hnonneg z hz t ht)
    refine ⟨⟨hWU hWΦ, hRΦ⟩, ?_⟩
    rw [← hgeq ⟨hWΦ, hRΦ⟩]
    exact hΦderiv₀ z hz.1 t ⟨by linarith [ht.1], ht.2⟩
  have hinterior : ∀ z ∈ V₀ ∩ range I, ∀ t ∈ Ioo 0 ε₀,
      Φ (z, t) ∈ interior (range I) := by
    intro z hz t ht
    apply (hρinterior _ (hΦΩ₀ ⟨hz.1, ⟨by linarith [ht.1], ht.2⟩⟩).1.1).2
    have hlt := hmono z hz.1 h0 ⟨by linarith [ht.1], ht.2⟩ ht.1
    dsimp only at hlt
    rw [hzero₀ z hz.1] at hlt
    exact lt_of_le_of_lt ((hρrange z (hV₀Ω hz.1).1.1).1 hz.2) hlt
  have htraj : ∀ᶠ t : ℝ in 𝓝 0, Φ (modelBoundaryParam I p, t) ∈ V₀ := by
    have hcont : ContinuousAt (fun z : E × ℝ ↦ Φ z) (modelBoundaryParam I p, 0) :=
      hΦ₀.continuousOn.continuousAt
        ((hV₀.prod isOpen_Ioo).mem_nhds ⟨hpV₀, h0⟩)
    have hpath : ContinuousAt (fun t : ℝ ↦ (modelBoundaryParam I p, t)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have hp0 : Φ (modelBoundaryParam I p, 0) ∈ V₀ := by
      rw [hzero₀ _ hpV₀]
      exact hpV₀
    exact (hcont.comp hpath).preimage_mem_nhds (hV₀.mem_nhds hp0)
  obtain ⟨δ, hδ, hδtraj⟩ := Metric.mem_nhds_iff.mp htraj
  let ε : ℝ := min (ε₀ / 2) (δ / 2)
  have hε : 0 < ε := lt_min (half_pos hε₀) (half_pos hδ)
  have hεε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have htrajIcc : ∀ t ∈ Icc (0 : ℝ) ε, Φ (modelBoundaryParam I p, t) ∈ V₀ := by
    intro t ht
    apply hδtraj
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hεδ
  have hnear : ∀ᶠ z : E in 𝓝 (modelBoundaryParam I p),
      ∀ t ∈ Icc (0 : ℝ) ε, Φ (z, t) ∈ V₀ := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := modelBoundaryParam I p)
    intro t ht
    have htI : t ∈ Ioo (-ε₀) ε₀ := ⟨by linarith [ht.1], ht.2.trans_lt hεε₀⟩
    have hcont : ContinuousAt (fun z : E × ℝ ↦ Φ z) (modelBoundaryParam I p, t) :=
      hΦ₀.continuousOn.continuousAt
        ((hV₀.prod isOpen_Ioo).mem_nhds ⟨hpV₀, htI⟩)
    exact hcont.preimage_mem_nhds (hV₀.mem_nhds (htrajIcc t ht))
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hnear
  let W : Set E := V ∩ V₀
  have hW : IsOpen W := hV.inter hV₀
  have hpW : modelBoundaryParam I p ∈ W := ⟨hpV, hpV₀⟩
  have hWsub : W ⊆ {x | ∀ t ∈ Icc (0 : ℝ) ε, Φ (x, t) ∈ V₀} :=
    fun z hz => hVsub hz.1
  have hWV₀ : W ⊆ V₀ := inter_subset_right
  refine ⟨ε, hε, V₀, hV₀, hpV₀, W, hW, hpW, hWV₀, Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hzero₀ z hz
  · exact hΦ₀.mono (Set.prod_mono (Subset.rfl) (fun t ht =>
      ⟨by linarith [ht.1, hεε₀], ht.2.trans hεε₀⟩))
  · intro z hz t ht
    exact hflowU z hz t ⟨ht.1, ht.2.trans_le hεε₀.le⟩
  · intro z hz t ht
    exact hinterior z hz t ⟨ht.1, ht.2.trans_le hεε₀.le⟩
  · intro z hz t ht
    exact hWsub hz t ht
  · intro t ht z hz w hw heq
    by_cases ht0 : t = 0
    · rw [ht0] at heq
      simpa only [hzero₀ z (hWV₀ hz), hzero₀ w (hWV₀ hw)] using heq
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htI : t ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, ht.2.trans_lt hεε₀⟩
      have hzcurve : ∀ u ∈ Ioo (-ε₀) ε₀,
          HasDerivAt (fun s ↦ Φ (z, s)) (g (Φ (z, u))) u :=
        fun u hu => hΦderiv₀ z (hWV₀ hz) u hu
      have hwcurve : ∀ u ∈ Ioo (-ε₀) ε₀,
          HasDerivAt (fun s ↦ Φ (w, s)) (g (Φ (w, u))) u :=
        fun u hu => hΦderiv₀ w (hWV₀ hw) u hu
      have hzmap : MapsTo (fun s ↦ Φ (z, s)) (Ioo (-ε₀) ε₀) Ω :=
        fun u hu => hΦΩ₀ ⟨hWV₀ hz, hu⟩
      have hwmap : MapsTo (fun s ↦ Φ (w, s)) (Ioo (-ε₀) ε₀) Ω :=
        fun u hu => hΦΩ₀ ⟨hWV₀ hw, hu⟩
      have heqOn := DifferentialGeometry.Analysis.ODE.Flow.orbit_unique_on hΩ
        ((hg.mono (fun z hz => by exact hz.1.2)).of_le (by norm_num)) htI hzcurve hwcurve hzmap heq
      have hzeroeq := heqOn h0
      simpa only [hzero₀ z (hWV₀ hz), hzero₀ w (hWV₀ hw)] using hzeroeq
  · intro z hz s hs t ht
    have hzV : z ∈ V₀ := hWV₀ hz
    have haV : Φ (z, s) ∈ V₀ := hWsub hz s hs
    by_cases ht0 : t = 0
    · rw [ht0, add_zero]
      exact hzero₀ (Φ (z, s)) haV
    · by_cases htE : t = ε
      · have hs0 : s = 0 := by
          have : ε ≤ ε - s := by simpa only [htE] using ht.2
          linarith [hs.1]
        rw [htE, hs0, hzero₀ z hzV, zero_add]
      · have htle : t ≤ ε := ht.2.trans (sub_le_self ε hs.1)
        have htlt : t < ε := lt_of_le_of_ne htle htE
        have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hcurve₁ : ∀ u ∈ Ioo (-ε) ε,
            HasDerivAt (fun r ↦ Φ (Φ (z, s), r)) (g (Φ (Φ (z, s), u))) u := by
          intro u hu
          exact hΦderiv₀ (Φ (z, s)) haV u
            ⟨by linarith [hu.1, hεε₀], hu.2.trans hεε₀⟩
        have hεhalf : ε ≤ ε₀ / 2 := min_le_left _ _
        have hcurve₂ : ∀ u ∈ Ioo (-ε) ε,
            HasDerivAt (fun r ↦ Φ (z, s + r)) (g (Φ (z, s + u))) u := by
          intro u hu
          have hsu : s + u ∈ Ioo (-ε₀) ε₀ :=
            ⟨by linarith [hs.1, hu.1, hεε₀.le], by linarith [hs.2, hu.2, hεhalf]⟩
          exact (hΦderiv₀ z hzV (s + u) hsu).comp_const_add s u
        have hmap₁ : MapsTo (fun u ↦ Φ (Φ (z, s), u)) (Ioo (-ε) ε) Ω := by
          intro u hu
          exact hΦΩ₀ ⟨haV, ⟨by linarith [hu.1, hεε₀], hu.2.trans hεε₀⟩⟩
        have hmap₂ : MapsTo (fun u ↦ Φ (z, s + u)) (Ioo (-ε) ε) Ω := by
          intro u hu
          exact hΦΩ₀ ⟨hzV, ⟨by linarith [hs.1, hu.1, hεε₀.le],
            by linarith [hs.2, hu.2, hεhalf]⟩⟩
        have h0ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
        have hinit : Φ (Φ (z, s), (0 : ℝ)) = Φ (z, s + 0) := by
          rw [hzero₀ (Φ (z, s)) haV, add_zero]
        have heqI := DifferentialGeometry.Analysis.ODE.Flow.orbit_unique_on hΩ
          ((hg.mono (fun z hz => by exact hz.1.2)).of_le (by norm_num)) h0ε hcurve₁ hcurve₂ hmap₁ hinit
        exact heqI ⟨by linarith [ht.1], htlt⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_inward_localFlow
    {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (hinward : ∃ (w : TangentSpace hI.boundaryI x) (c : ℝ), 0 < c ∧
      v x.1 = DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x w + c • inwardCoord x) :
    ∃ ε > 0, ∃ V : Set M, IsOpen V ∧ x.1 ∈ V ∧
      ∃ Φ : M × ℝ → M,
        (∀ y ∈ V, Φ (y, 0) = y) ∧
        ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ (V ×ˢ Ico 0 ε) ∧
        (∀ y ∈ V, IsMIntegralCurveOn (fun t ↦ Φ (y, t)) v (Ico 0 ε)) ∧
        ∀ y ∈ V, ∀ t ∈ Ioo 0 ε, I.IsInteriorPoint (Φ (y, t)) := by
  let c := extChartAt I x.1
  let p := extChartAt hI.boundaryI x x
  have hp : modelBoundaryParam I p = c x.1 :=
    modelBoundaryParam_extChartAt_boundary x x (mem_chart_source H x.1)
  let w : E → E := fun z ↦ tangentCoordChange I (c.symm z) x.1 (c.symm z) (v (c.symm z))
  have hw : ContDiffOn ℝ ∞ w c.target := contDiffOn_chartVectorField hv x.1
  obtain ⟨U₀, hU₀, hU₀c⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I := I) x.1)
  obtain ⟨U, hUU₀, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  have hUc : U ∩ range I ⊆ c.target := fun z hz ↦ hU₀c ⟨hUU₀ hz.1, hz.2⟩
  have hwIn : ∃ (a : hI.boundaryE) (r : ℝ), 0 < r ∧
      w (modelBoundaryParam I p) = fderiv ℝ (modelBoundaryParam I) p a + r • hI.inwardCoordE := by
    obtain ⟨a, r, hr, hva⟩ := hinward
    refine ⟨tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x a, r, hr, ?_⟩
    change tangentCoordChange I (c.symm (modelBoundaryParam I p)) x.1
      (c.symm (modelBoundaryParam I p)) (v (c.symm (modelBoundaryParam I p))) = _
    have hcx : c.symm (modelBoundaryParam I p) = x.1 := by
      rw [hp]
      exact c.left_inv (mem_extChartAt_source x.1)
    rw [hcx,
      tangentCoordChange_self (I := I) (x := x.1) (z := x.1) (v := v x.1)
        (mem_extChartAt_source x.1), hva]
    have ha := boundaryInclusionMfderiv_model x a
    have hi := inwardCoord_eq x
    change DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x a + r • inwardCoord x = _
    change DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x a = fderiv ℝ (modelBoundaryParam I) p
      (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x a) at ha
    change inwardCoord x = hI.inwardCoordE at hi
    rw [ha, hi]
  obtain ⟨ε, hε, W, hW, hpW, hWU, Ψ, hzero, hΨ, hflow, hinside⟩ :=
    exists_inward_localFlow_of_model I hU (hp.symm ▸ hxU) (hw.mono hUc) hwIn
  let V := c.source ∩ c ⁻¹' W
  have hV : IsOpen V := (continuousOn_extChartAt x.1).isOpen_inter_preimage
    (isOpen_extChartAt_source x.1) hW
  have hxV : x.1 ∈ V := ⟨mem_extChartAt_source x.1, by
    simpa only [mem_preimage, hp] using hpW⟩
  have hstart : ∀ y ∈ V, c y ∈ W ∩ range I :=
    fun y hy ↦ ⟨hy.2, extChartAt_target_subset_range x.1 (c.map_source hy.1)⟩
  have htarget : ∀ y ∈ V, ∀ t ∈ Ico 0 ε, Ψ (c y, t) ∈ c.target :=
    fun y hy t ht ↦ hUc (hflow _ (hstart y hy) t ht).1
  let Φ : M × ℝ → M := fun z ↦ c.symm (Ψ (c z.1, z.2))
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ (V ×ˢ Ico 0 ε) := by
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c V :=
      (contMDiffOn_extChartAt (I := I) (x := x.1)).mono (fun y hy ↦ by
        simpa only [c, extChartAt_source] using hy.1)
    have hmap : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, E × ℝ) ∞
        (fun z : M × ℝ ↦ (c z.1, z.2)) (V ×ˢ Ico 0 ε) :=
      (hc.comp contMDiffOn_fst Set.mapsTo_fst_prod).prodMk_space contMDiffOn_snd
    exact (contMDiffOn_extChartAt_symm x.1).comp
      (hΨ.contMDiffOn.comp hmap (fun z hz ↦ ⟨hz.1.2, by
        exact ⟨by linarith [hz.2.1], hz.2.2⟩⟩))
      (fun z hz ↦ htarget z.1 hz.1 z.2 hz.2)
  refine ⟨ε, hε, V, hV, hxV, Φ, ?_, hΦ, ?_, ?_⟩
  · intro y hy
    change c.symm (Ψ (c y, 0)) = y
    rw [hzero _ hy.2, c.left_inv hy.1]
  · intro y hy
    apply isMIntegralCurveOn_chartInverse x.1 (hmem := fun t ht ↦ htarget y hy t ht)
    intro t ht
    have hd := (hflow _ (hstart y hy) t ht).2.hasDerivWithinAt (s := Ico 0 ε)
    have hsrc : c.symm (Ψ (c y, t)) ∈ (chartAt H x.1).source := by
      simpa only [c, extChartAt_source] using c.map_target (htarget y hy t ht)
    rw [(hasMFDerivAt_extChartAt hsrc).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hsrc]
    exact hd
  · intro y hy t ht
    have hqt := htarget y hy t ⟨ht.1.le, ht.2⟩
    have hqi := hinside _ (hstart y hy) t ht
    have hsrc : c.symm (Ψ (c y, t)) ∈ (chartAt H x.1).source := by
      simpa only [c, extChartAt_source] using c.map_target hqt
    apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x.1) hsrc).2
    change c (c.symm (Ψ (c y, t))) ∈ interior c.target
    rw [c.right_inv hqt, mem_interior_iff_mem_nhds]
    have hn := extChartAt_target_mem_nhdsWithin_of_mem hqt
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hqi)] at hn

theorem exists_boundary_local_flow
    {v : (y : M) → TangentSpace I y}
    (hv : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (x : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold I M)
    (hinward : ∃ (w : TangentSpace hI.boundaryI x) (c : ℝ), 0 < c ∧
      v x.1 = DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x w + c • inwardCoord x) :
    ∃ O : TopologicalSpace.Opens M, x.1 ∈ O ∧ ∃ ε > 0, ∃ Φ : M × ℝ → M,
      ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ ((O : Set M) ×ˢ Icc 0 ε) ∧
      (∀ y ∈ O, Φ (y, 0) = y) ∧
      (∀ y ∈ O, IsMIntegralCurveOn (fun t ↦ Φ (y, t)) v (Icc 0 ε)) ∧
      (∀ y ∈ O, ∀ t ∈ Ioc 0 ε, I.IsInteriorPoint (Φ (y, t))) ∧
      (∀ t ∈ Icc 0 ε, InjOn (fun y ↦ Φ (y, t)) O) ∧
      (∀ y ∈ O, ∀ s ∈ Icc 0 ε, ∀ t ∈ Icc 0 (ε - s),
        Φ (Φ (y, s), t) = Φ (y, s + t)) := by
  let c := extChartAt I x.1
  let p := extChartAt hI.boundaryI x x
  have hp : modelBoundaryParam I p = c x.1 :=
    modelBoundaryParam_extChartAt_boundary x x (mem_chart_source H x.1)
  let w : E → E := fun z ↦ tangentCoordChange I (c.symm z) x.1 (c.symm z) (v (c.symm z))
  have hw : ContDiffOn ℝ ∞ w c.target := contDiffOn_chartVectorField hv x.1
  obtain ⟨U₀, hU₀, hU₀c⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (extChartAt_target_mem_nhdsWithin (I := I) x.1)
  obtain ⟨U, hUU₀, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  have hUc : U ∩ range I ⊆ c.target := fun z hz ↦ hU₀c ⟨hUU₀ hz.1, hz.2⟩
  have hwIn : ∃ (a : hI.boundaryE) (r : ℝ), 0 < r ∧
      w (modelBoundaryParam I p) = fderiv ℝ (modelBoundaryParam I) p a + r • hI.inwardCoordE := by
    obtain ⟨a, r, hr, hva⟩ := hinward
    refine ⟨tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x a, r, hr, ?_⟩
    change tangentCoordChange I (c.symm (modelBoundaryParam I p)) x.1
      (c.symm (modelBoundaryParam I p)) (v (c.symm (modelBoundaryParam I p))) = _
    have hcx : c.symm (modelBoundaryParam I p) = x.1 := by
      rw [hp]
      exact c.left_inv (mem_extChartAt_source x.1)
    rw [hcx,
      tangentCoordChange_self (I := I) (x := x.1) (z := x.1) (v := v x.1)
        (mem_extChartAt_source x.1), hva]
    have ha := boundaryInclusionMfderiv_model x a
    have hi := inwardCoord_eq x
    change DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x a + r • inwardCoord x = _
    change DifferentialGeometry.Geometry.Boundary.Metric.boundaryInclusionMfderiv x a = fderiv ℝ (modelBoundaryParam I) p
      (tangentSpaceModelContinuousLinearEquiv (I := hI.boundaryI) x a) at ha
    change inwardCoord x = hI.inwardCoordE at hi
    rw [ha, hi]
    rfl
  obtain ⟨εs, hεs, K, hK, hpK, O, hO, hpO, hOK, Ψ, hzero, hΨ, hflow, hinside,
    hflowO, hinj, hadd⟩ :=
    exists_inward_localFlow_of_model_strong hU (hp.symm ▸ hxU) (hw.mono hUc) hwIn
  let ε : ℝ := εs / 2
  have hε : 0 < ε := half_pos hεs
  have hεεs : ε < εs := half_lt_self hεs
  let V := c.source ∩ c ⁻¹' O
  have hV : IsOpen V := (continuousOn_extChartAt x.1).isOpen_inter_preimage
    (isOpen_extChartAt_source x.1) hO
  have hxV : x.1 ∈ V := ⟨mem_extChartAt_source x.1, by
    simpa only [mem_preimage, hp] using hpO⟩
  have hstartO : ∀ y ∈ V, c y ∈ O := fun y hy ↦ hy.2
  have hstart : ∀ y ∈ V, c y ∈ K ∩ range I :=
    fun y hy ↦ ⟨hOK (hstartO y hy), extChartAt_target_subset_range x.1 (c.map_source hy.1)⟩
  have htarget : ∀ y ∈ V, ∀ t ∈ Icc 0 ε, Ψ (c y, t) ∈ c.target := by
    intro y hy t ht
    exact hUc (hflow _ (hstart y hy) t ⟨ht.1, ht.2.trans_lt hεεs⟩).1
  let Φ : M × ℝ → M := fun z ↦ c.symm (Ψ (c z.1, z.2))
  have hΦcoord : ∀ y ∈ V, ∀ t ∈ Icc 0 ε, c (Φ (y, t)) = Ψ (c y, t) := by
    intro y hy t ht
    change c (c.symm (Ψ (c y, t))) = Ψ (c y, t)
    exact c.right_inv (htarget y hy t ht)
  have hΦcoordK : ∀ w : M, w ∈ c.source → c w ∈ K ∩ range I →
      ∀ t ∈ Icc 0 ε, c (Φ (w, t)) = Ψ (c w, t) := by
    intro w hw hwK t ht
    change c (c.symm (Ψ (c w, t))) = Ψ (c w, t)
    exact c.right_inv (hUc (hflow (c w) hwK t ⟨ht.1, ht.2.trans_lt hεεs⟩).1)
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ)) I ∞ Φ (V ×ˢ Icc 0 ε) := by
    let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
    have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c V :=
      (contMDiffOn_extChartAt (I := I) (x := x.1)).mono (fun y hy ↦ by
        simpa only [c, extChartAt_source] using hy.1)
    have hmap : ContMDiffOn (I.prod 𝓘(ℝ)) 𝓘(ℝ, E × ℝ) ∞
        (fun z : M × ℝ ↦ (c z.1, z.2)) (V ×ˢ Icc 0 ε) :=
      (hc.comp contMDiffOn_fst Set.mapsTo_fst_prod).prodMk_space
        contMDiffOn_snd
    exact (contMDiffOn_extChartAt_symm x.1).comp
      (hΨ.contMDiffOn.comp hmap (fun z hz ↦ ⟨hOK hz.1.2, by
        exact ⟨by linarith [hz.2.1], hz.2.2.trans_lt hεεs⟩⟩))
      (fun z hz ↦ htarget z.1 hz.1 z.2 hz.2)
  refine ⟨⟨V, hV⟩, hxV, ε, hε, Φ, hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change c.symm (Ψ (c y, 0)) = y
    rw [hzero (c y) (hOK hy.2), c.left_inv hy.1]
  · intro y hy
    apply isMIntegralCurveOn_chartInverse x.1 (hmem := fun t ht ↦ htarget y hy t ht)
    intro t ht
    have hd := (hflow _ (hstart y hy) t ⟨ht.1, ht.2.trans_lt hεεs⟩).2.hasDerivWithinAt (s := Icc 0 ε)
    have hsrc : c.symm (Ψ (c y, t)) ∈ (chartAt H x.1).source := by
      simpa only [c, extChartAt_source] using c.map_target (htarget y hy t ht)
    rw [(hasMFDerivAt_extChartAt hsrc).mfderiv, mfderiv_chartAt_eq_tangentCoordChange hsrc]
    exact hd
  · intro y hy t ht
    have hqt := htarget y hy t ⟨ht.1.le, ht.2⟩
    have hqi := hinside _ (hstart y hy) t ⟨ht.1, ht.2.trans_lt hεεs⟩
    have hsrc : c.symm (Ψ (c y, t)) ∈ (chartAt H x.1).source := by
      simpa only [c, extChartAt_source] using c.map_target hqt
    apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x.1) hsrc).2
    change c (c.symm (Ψ (c y, t))) ∈ interior c.target
    rw [c.right_inv hqt, mem_interior_iff_mem_nhds]
    have hn := extChartAt_target_mem_nhdsWithin_of_mem hqt
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hqi)] at hn
  · intro t ht y hy z hz heq
    have hcy : Ψ (c y, t) = Ψ (c z, t) := by
      calc
        Ψ (c y, t) = c (Φ (y, t)) := (hΦcoord y hy t ht).symm
        _ = c (Φ (z, t)) := congrArg c heq
        _ = Ψ (c z, t) := hΦcoord z hz t ht
    have hcz : c y = c z := hinj t ⟨ht.1, ht.2.trans hεεs.le⟩
      (hstartO y hy) (hstartO z hz) hcy
    exact c.injOn hy.1 hz.1 hcz
  · intro y hy s hs t ht
    have hcoord (u : ℝ) (hu : u ∈ Icc 0 ε) : c (Φ (y, u)) = Ψ (c y, u) :=
      hΦcoord y hy u hu
    have hhalfSrc : Φ (y, s) ∈ c.source := c.map_target (htarget y hy s hs)
    have hhalfK : c (Φ (y, s)) ∈ K := by
      rw [hΦcoord y hy s hs]
      exact hflowO (c y) (hstartO y hy) s ⟨hs.1, hs.2.trans hεεs.le⟩
    have hhalfRange : c (Φ (y, s)) ∈ range I := by
      rw [hΦcoord y hy s hs]
      exact (hflow (c y) (hstart y hy) s ⟨hs.1, hs.2.trans_lt hεεs⟩).1.2
    have htI : t ∈ Icc 0 ε := ⟨ht.1, ht.2.trans (sub_le_self ε hs.1)⟩
    have hstI : s + t ∈ Icc 0 ε := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hleft : c (Φ (Φ (y, s), t)) = Ψ (Ψ (c y, s), t) := by
      have h := hΦcoordK (Φ (y, s)) hhalfSrc ⟨hhalfK, hhalfRange⟩ t htI
      rw [hΦcoord y hy s hs] at h
      exact h
    have hright : c (Φ (y, s + t)) = Ψ (c y, s + t) := by
      exact hΦcoord y hy (s + t) hstI
    have htbound : t ≤ εs - s := by linarith [ht.2, hs.1, hεεs.le]
    have hmodel := hadd (c y) (hstartO y hy) s ⟨hs.1, hs.2.trans hεεs.le⟩ t
      ⟨ht.1, htbound⟩
    have heqc : c (Φ (Φ (y, s), t)) = c (Φ (y, s + t)) := by
      rw [hleft, hright, hmodel]
    apply c.injOn
    · exact c.map_target (hUc (hflow (c (Φ (y, s))) ⟨hhalfK, hhalfRange⟩ t
        ⟨ht.1, by linarith [ht.2, hs.1, hεεs]⟩).1)
    · exact c.map_target (htarget y hy (s + t) hstI)
    · exact heqc

end DifferentialGeometry.Geometry.Boundary
