module

public import DifferentialGeometry.Geometry.Metric.CurveVariation
public import DifferentialGeometry.Geometry.Metric.LoopDistance
public import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChartReflection
public import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength

@[expose] public section

noncomputable section

open Bundle Manifold Set DifferentialGeometry Function MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianCurveSpeed_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) (t : ℝ) :
    riemannianCurveSpeed g (fun _ => q) t = 0 := by
  unfold riemannianCurveSpeed
  rw [mfderiv_const]
  change Real.sqrt (g.inner q 0 0) = 0
  simp only [map_zero, Real.sqrt_zero]

theorem riemannianCurveLength_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (q : M) (a b : ℝ) : riemannianCurveLength g (fun _ => q) a b = 0 := by
  simp [riemannianCurveLength, riemannianCurveELength, riemannianCurveSpeed_const]

variable [FiniteDimensional ℝ E] [CompactSpace M] [T3Space M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem loopPoint_edist_le_length (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (θ : loopCircle) :
    riemannianEDistOf g (γ 0) (γ θ) ≤
      ENNReal.ofReal (riemannianCurveLength g (fun t => γ (t : loopCircle)) 0 1) := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hγ' : LipschitzWith C γ := hγ
  have hr : LipschitzWith C (fun t : ℝ => γ (t : loopCircle)) := by
    simpa only [mul_one, Function.comp_def] using! hγ'.comp loopCircle_projection_lipschitz
  have hvar := riemannianCurveVariation_eq_elength g hr 0 1
  change eVariationOn (fun t : ℝ => γ (t : loopCircle)) (Icc 0 1) =
    riemannianCurveELength g (fun t => γ (t : loopCircle)) 0 1 at hvar
  rw [riemannianCurveLength,
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (riemannianCurveELength_le_of_lipschitz g hr 0 1)), ← hvar]
  let a := AddCircle.equivIco (1 : ℝ) 0 θ
  have ha : (a.val : loopCircle) = θ := AddCircle.coe_equivIco
  have hamem : a.val ∈ Icc (0 : ℝ) 1 := ⟨a.property.1, by simpa only [zero_add] using a.property.2.le⟩
  change edist (γ 0) (γ θ) ≤ _
  rw [← ha]
  exact eVariationOn.edist_le (fun t : ℝ => γ (t : loopCircle))
    (x := 0) (y := a.val) ⟨le_rfl, zero_le_one⟩ hamem

theorem loopDistance_from_constant_le_length (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y) :
    (riemannianLoopDistance g (ContinuousMap.const loopCircle (γ 0)) γ : ℝ) ≤
      riemannianCurveLength g (fun t => γ (t : loopCircle)) 0 1 := by
  have h : (riemannianLoopDistance g (ContinuousMap.const loopCircle (γ 0)) γ : ℝ≥0∞) ≤
      ENNReal.ofReal (riemannianCurveLength g (fun t => γ (t : loopCircle)) 0 1) := by
    rw [riemannianLoopDistance_coe]
    exact iSup_le (fun θ => loopPoint_edist_le_length g γ hγ θ)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (riemannianCurveLength_nonneg g _ _ _)] using h'

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Metric.CurveVariation

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [finiteDimensionalE : FiniteDimensional ℝ E] [boundarylessI : I.Boundaryless]
  [t2Q : T2Space Q] [compactQ : CompactSpace Q] [connectedQ : ConnectedSpace Q]

include finiteDimensionalE boundarylessI t2Q compactQ

omit boundarylessI connectedQ in
private theorem exists_pos_derivative_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I Q) (f : Q → F)
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ q (v : TangentSpace I q),
      ‖mfderiv I 𝓘(ℝ, F) f q v‖ ≤ C * Real.sqrt (g.inner q v v) := by
  let U := MetricUnitTangent (I := I) (M := Q) g
  let : CompactSpace U := isCompact_univ_iff.mp (metricUnit_compact g)
  have ht : Continuous (fun p : TangentBundle I Q =>
      mfderiv I 𝓘(ℝ, F) f p.proj p.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
      (hf.continuous_tangentMap le_rfl))
  have hn : Continuous (fun p : U => ‖mfderiv I 𝓘(ℝ, F) f p.1.proj p.1.2‖) :=
    (ht.comp continuous_subtype_val).norm
  obtain ⟨B, hB⟩ := (isCompact_range hn).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp
  · let r := Real.sqrt (g.inner q v v)
    have hr : 0 < r := Real.sqrt_pos.mpr (g.pos q v hv)
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hr2 : r ^ 2 = g.inner q v v := Real.sq_sqrt (g.pos q v hv).le
    let w : TangentSpace I q := r⁻¹ • v
    have hw : g.inner q w w = 1 := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      rw [← hr2]
      field_simp
    let p : U := ⟨(⟨q, w⟩ : TangentBundle I Q), hw⟩
    have hb : ‖mfderiv I 𝓘(ℝ, F) f q w‖ ≤ max 1 B :=
      (hB ⟨p, rfl⟩).trans (le_max_right _ _)
    have hvw : v = r • w := by
      simp only [w, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have heq : ‖mfderiv I 𝓘(ℝ, F) f q v‖ =
        r * ‖mfderiv I 𝓘(ℝ, F) f q w‖ := by
      conv_lhs => rw [hvw, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact heq.trans_le ((mul_le_mul_of_nonneg_left hb hr.le).trans_eq (mul_comm _ _))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
private theorem edist_le_of_derivative_bound
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : SmoothRiemannianMetric I Q) (f : Q → F)
    (hf : ContMDiff I 𝓘(ℝ, F) 1 f) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ q (v : TangentSpace I q),
      ‖mfderiv I 𝓘(ℝ, F) f q v‖ ≤ C * Real.sqrt (g.inner q v v)) (x y : Q) :
    edist (f x) (f y) ≤ ENNReal.ofReal C * riemannianEDistOf g x y := by
  have hC0 : ENNReal.ofReal C ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hC)
  rw [edistOf_iInf, ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
  refine le_iInf fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne hC0 ENNReal.ofReal_ne_top]
  refine le_iInf fun hγ => ?_
  have hmap : ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) 1 (γ.map hf.continuous) :=
    hf.comp hγ
  rw [IsRiemannianManifold.out (I := 𝓘(ℝ, F))]
  have hpath : Manifold.riemannianEDist 𝓘(ℝ, F) (f x) (f y) ≤
      ∫⁻ t, ‖mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (γ.map hf.continuous) t 1‖ₑ := by
    rw [Manifold.riemannianEDist_def]
    exact iInf₂_le (γ.map hf.continuous) hmap
  refine hpath.trans ?_
  rw [← lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  have hderiv : mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (γ.map hf.continuous) t 1 =
      mfderiv I 𝓘(ℝ, F) f (γ t) (mfderiv (𝓡∂ 1) I γ t 1) := by
    change mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (f ∘ γ) t 1 = _
    exact mfderiv_comp_apply t (hf.mdifferentiable one_ne_zero (γ t))
      (hγ.mdifferentiable one_ne_zero t) 1
  dsimp only
  rw [← ofReal_norm, norm_tangentSpace_vectorSpace, hderiv]
  have hb := hbound (γ t) (mfderiv (𝓡∂ 1) I γ t 1)
  rw [norm_tangentSpace_vectorSpace] at hb
  exact (ENNReal.ofReal_le_ofReal hb).trans_eq
    (ENNReal.ofReal_mul hC.le)

omit connectedQ in
theorem ae_mdifferentiable_loopLift (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hlip : IsLipschitzLoop g γ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (loopLift γ) t := by
  have hquot : LipschitzWith 1 (fun t : ℝ => (t : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  obtain ⟨N, ⟨e⟩⟩ := smoothLoopEmbedding_exists (I := I) (Q := Q)
  obtain ⟨C, hC, hbound⟩ := exists_pos_derivative_bound g e.map (e.smooth.of_le (by simp))
  let Cn : ℝ≥0 := ⟨C, hC.le⟩
  have hCn : ENNReal.ofReal C = (Cn : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq]
    rfl
  obtain ⟨L, hL⟩ := hlip
  have hlip : LipschitzWith (Cn * L) (e.map ∘ loopLift γ) := by
    intro x y
    have hq : edist (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) ≤
        edist x y := by
      simpa only [ENNReal.coe_one, one_mul] using hquot x y
    change edist (e.map (γ (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)))
      (e.map (γ (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle))) ≤ _
    calc
      _ ≤ ENNReal.ofReal C * riemannianEDistOf g (γ (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle))
          (γ (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) :=
        edist_le_of_derivative_bound g e.map (e.smooth.of_le (by simp)) hC (fun q v => by
          rw [norm_tangentSpace_vectorSpace]
          exact hbound q v) _ _
      _ ≤ ENNReal.ofReal C * ((L : ℝ≥0∞) *
          edist (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) :=
        mul_le_mul' le_rfl (hL _ _)
      _ ≤ ENNReal.ofReal C * ((L : ℝ≥0∞) * edist x y) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hq)
      _ = _ := by rw [hCn, ENNReal.coe_mul, mul_assoc]
  have hc : Continuous (loopLift γ) := γ.continuous.comp hquot.continuous
  have ha := hlip.ae_differentiableAt (μ := volume)
  filter_upwards [ae_restrict_of_ae ha] with t ht
  have hwithin := DifferentialGeometry.Analysis.mdifferentiableWithinAt_of_injective_mfderiv_comp
    (e := e.map) (he := e.smooth.of_le (by simp)) (u := loopLift γ) (s := univ)
    (z := t) (hz := Set.mem_univ t) (hu := hc.continuousWithinAt)
    (hi := e.injective_mfderiv _) (hh := ht.differentiableWithinAt)
  simpa only [mdifferentiableWithinAt_univ] using hwithin

omit finiteDimensionalE t2Q compactQ connectedQ in
private theorem continuous_inverseChart_metricQuad
    (g : SmoothRiemannianMetric I Q) (q : Q) :
    Continuous (fun p : (extChartAt I q).target × E =>
      g.inner ((extChartAt I q).symm p.1)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I q).symm (extChartAt I q).target p.1 p.2)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I q).symm (extChartAt I q).target p.1 p.2)) := by
  let T := (extChartAt I q).target
  let A : T × E → TangentBundle 𝓘(ℝ, E) E := fun p => ⟨p.1, p.2⟩
  have hA : Continuous A :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hr := (contMDiffOn_extChartAt_symm (I := I) (n := 1) q).continuousOn_tangentMapWithin
    le_rfl (isOpen_extChartAt_target (I := I) q).uniqueMDiffOn
  have hA' : Continuous (fun p : T × E =>
      (⟨A p, p.1.2⟩ : {z : TangentBundle 𝓘(ℝ, E) E | z.proj ∈ T})) :=
    hA.subtype_mk _
  exact (DifferentialGeometry.Geometry.continuous_metric_quadraticForm g).comp (hr.domRestrict.comp hA')

omit t2Q compactQ connectedQ in
private theorem aemeasurable_inverseChart_metricQuad
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V}
    (g : SmoothRiemannianMetric I Q) (q : Q)
    {U : Set V} (hU : MeasurableSet U) (F : V → E) (hF : ContinuousOn F U)
    (hFT : MapsTo F U (extChartAt I q).target) (v : V) :
    AEMeasurable (fun z =>
      g.inner ((extChartAt I q).symm (F z))
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I q).symm (extChartAt I q).target
          (F z) (fderiv ℝ F z v))
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I q).symm (extChartAt I q).target
          (F z) (fderiv ℝ F z v))) (μ.restrict U) := by
  borelize E
  let c := extChartAt I q
  let G : c.target × E → ℝ := fun p =>
    g.inner (c.symm p.1)
      (mfderivWithin 𝓘(ℝ, E) I c.symm c.target p.1 p.2)
      (mfderivWithin 𝓘(ℝ, E) I c.symm c.target p.1 p.2)
  have hG : Continuous G := continuous_inverseChart_metricQuad g q
  apply aemeasurable_restrict_of_measurable_subtype hU
  have hcoord : Continuous (fun z : U => (⟨F z, hFT z.2⟩ : c.target)) :=
    hF.domRestrict.subtype_mk _
  have hdv : Measurable (fun z : V => fderiv ℝ F z v) :=
    measurable_fderiv_apply_const ℝ F v
  have hdvU : Measurable (fun z : U => fderiv ℝ F z v) :=
    hdv.comp measurable_subtype_coe
  have hjet : Measurable (fun z : U =>
      ((⟨F z, hFT z.2⟩ : c.target), fderiv ℝ F z v)) :=
    hcoord.measurable.prodMk hdvU
  exact hG.measurable.comp hjet

omit t2Q compactQ connectedQ in
private theorem aemeasurable_metricQuad_mfderiv_on_chart
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V}
    (g : SmoothRiemannianMetric I Q) {Ω : Set V} (hΩ : IsOpen Ω)
    (u : V → Q) (hu : ContinuousOn u Ω)
    (hd : ∀ᵐ z ∂μ.restrict Ω, MDifferentiableAt 𝓘(ℝ, V) I u z)
    (q : Q) (v : V) :
    AEMeasurable (fun z => g.inner (u z)
      (mfderiv 𝓘(ℝ, V) I u z v) (mfderiv 𝓘(ℝ, V) I u z v))
      (μ.restrict (Ω ∩ u ⁻¹' (extChartAt I q).source)) := by
  borelize E
  let c := extChartAt I q
  let U : Set V := Ω ∩ u ⁻¹' c.source
  let F : V → E := c ∘ u
  have hU : IsOpen U := hu.isOpen_inter_preimage hΩ (isOpen_extChartAt_source q)
  have hF : ContinuousOn F U := (continuousOn_extChartAt (I := I) q).comp (hu.mono inter_subset_left)
    (fun z hz => hz.2)
  let J : V → ℝ := fun z =>
    g.inner (c.symm (F z))
      (mfderivWithin 𝓘(ℝ, E) I c.symm c.target (F z) (fderiv ℝ F z v))
      (mfderivWithin 𝓘(ℝ, E) I c.symm c.target (F z) (fderiv ℝ F z v))
  have hJ : AEMeasurable J (μ.restrict U) :=
    aemeasurable_inverseChart_metricQuad g q hU.measurableSet F hF
      (fun z hz => c.map_source hz.2) v
  apply hJ.congr
  filter_upwards [hd.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
    ae_restrict_mem hU.measurableSet] with z hdz hz
  have hzchart : u z ∈ (extChartAt I q).source := hz.2
  have hc : MDifferentiableAt I 𝓘(ℝ, E) c (u z) :=
    (contMDiffAt_extChartAt' (I := I) (n := 1)
      (by simpa only [extChartAt_source] using hzchart)).mdifferentiableAt (by simp)
  have hdF : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) F z := hc.comp z hdz
  have hsame : ∀ y ∈ U, u y = (c.symm ∘ F) y := by
    intro y hy
    exact (c.left_inv hy.2).symm
  let p : TangentBundle 𝓘(ℝ, V) V := ⟨z, v⟩
  have hcongr := tangentMapWithin_congr (I := 𝓘(ℝ, V)) (I' := I) hsame p hz
  have hchain := tangentMapWithin_comp_at (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, E)) (I'' := I)
    (f := F) (g := c.symm) (s := U) (u := c.target) p
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) q _ (c.map_source hz.2)).mdifferentiableWithinAt (by simp))
    hdF.mdifferentiableWithinAt (fun y hy => c.map_source hy.2)
    (hU.uniqueMDiffWithinAt hz)
  have hmap := hcongr.trans hchain
  rw [tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hz) hdz,
    tangentMapWithin_eq_tangentMap (hU.uniqueMDiffWithinAt hz) hdF] at hmap
  have hvalue := congrArg (fun p : TangentBundle I Q => g.inner p.proj p.2 p.2) hmap
  simp only [p, tangentMap, tangentMapWithin, mfderiv_eq_fderiv] at hvalue
  convert! hvalue.symm using 1

omit t2Q connectedQ in
private theorem aemeasurable_metricQuad_mfderiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V}
    (g : SmoothRiemannianMetric I Q)
    {Ω : Set V} (hΩ : IsOpen Ω) (u : V → Q) (hu : ContinuousOn u Ω)
    (hd : ∀ᵐ z ∂μ.restrict Ω, MDifferentiableAt 𝓘(ℝ, V) I u z) (v : V) :
    AEMeasurable (fun z => g.inner (u z)
      (mfderiv 𝓘(ℝ, V) I u z v) (mfderiv 𝓘(ℝ, V) I u z v)) (μ.restrict Ω) := by
  classical
  obtain ⟨a, ha⟩ := (isCompact_univ : IsCompact (univ : Set Q)).elim_finite_subcover
    (fun q : Q => (extChartAt I q).source) (fun q => isOpen_extChartAt_source q)
    (fun q _ => mem_iUnion.mpr ⟨q, mem_extChartAt_source q⟩)
  have hcover : Ω = ⋃ q : a, Ω ∩ u ⁻¹' (extChartAt I (q : Q)).source := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨q, hq⟩ := mem_iUnion.mp (ha (mem_univ (u z)))
      obtain ⟨hqa, hqz⟩ := mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨⟨q, hqa⟩, hz, hqz⟩
    · exact iUnion_subset fun _ => inter_subset_left
  rw [hcover]
  exact AEMeasurable.iUnion fun q : a =>
    aemeasurable_metricQuad_mfderiv_on_chart g hΩ u hu hd q v

omit boundarylessI connectedQ in
private theorem smoothLoopEmbedding_inverse_derivative_bound
    {N : ℕ} (g : SmoothRiemannianMetric I Q)
    (e : SmoothLoopEmbedding (I := I) (Q := Q) N) :
    ∃ C : ℝ, 0 < C ∧ ∀ q (v : TangentSpace I q),
      Real.sqrt (g.inner q v v) ≤
        C * ‖mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e.map q v‖ := by
  let F := EuclideanSpace ℝ (Fin N)
  let U := MetricUnitTangent (I := I) (M := Q) g
  let : CompactSpace U := isCompact_univ_iff.mp (metricUnit_compact g)
  have he1 : ContMDiff I 𝓘(ℝ, F) 1 e.map := e.smooth.of_le (by simp)
  have ht : Continuous (fun p : TangentBundle I Q =>
      mfderiv I 𝓘(ℝ, F) e.map p.proj p.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp
      (he1.continuous_tangentMap le_rfl))
  have hn : Continuous (fun p : U => ‖mfderiv I 𝓘(ℝ, F) e.map p.1.proj p.1.2‖) :=
    (ht.comp continuous_subtype_val).norm
  have hne (p : U) : mfderiv I 𝓘(ℝ, F) e.map p.1.proj p.1.2 ≠ 0 := by
    intro h
    have hv : p.1.2 = 0 := e.injective_mfderiv p.1.proj (by simpa using h)
    have hunit := p.2
    rw [hv] at hunit
    simp at hunit
  have hinv : Continuous (fun p : U => ‖mfderiv I 𝓘(ℝ, F) e.map p.1.proj p.1.2‖⁻¹) :=
    hn.inv₀ fun p => norm_ne_zero_iff.mpr (hne p)
  obtain ⟨B, hB⟩ := (isCompact_range hinv).bddAbove
  let C : ℝ := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun q v => ?_⟩
  by_cases hv : v = 0
  · subst v
    simp
  · let r := Real.sqrt (g.inner q v v)
    have hr : 0 < r := Real.sqrt_pos.mpr (g.pos q v hv)
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hr2 : r ^ 2 = g.inner q v v := Real.sq_sqrt (g.pos q v hv).le
    let w : TangentSpace I q := r⁻¹ • v
    have hw : g.inner q w w = 1 := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      rw [← hr2]
      field_simp
    let p : U := ⟨(⟨q, w⟩ : TangentBundle I Q), hw⟩
    have hb : ‖mfderiv I 𝓘(ℝ, F) e.map q w‖⁻¹ ≤ C :=
      (hB ⟨p, rfl⟩).trans (le_max_right _ _)
    have hnpos : 0 < ‖mfderiv I 𝓘(ℝ, F) e.map q w‖ := norm_pos_iff.mpr (hne p)
    have hunit : 1 ≤ C * ‖mfderiv I 𝓘(ℝ, F) e.map q w‖ :=
      (inv_le_iff_one_le_mul₀ hnpos).mp hb
    have hvw : v = r • w := by
      simp only [w, smul_smul, mul_inv_cancel₀ hr0, one_smul]
    have heq : ‖mfderiv I 𝓘(ℝ, F) e.map q v‖ =
        r * ‖mfderiv I 𝓘(ℝ, F) e.map q w‖ := by
      conv_lhs => rw [hvw, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      r = r * 1 := (mul_one r).symm
      _ ≤ r * (C * ‖mfderiv I 𝓘(ℝ, F) e.map q w‖) :=
        mul_le_mul_of_nonneg_left hunit hr.le
      _ = C * (r * ‖mfderiv I 𝓘(ℝ, F) e.map q w‖) := by ring
      _ = C * ‖mfderiv I 𝓘(ℝ, F) e.map q v‖ := by rw [← heq]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit boundarylessI connectedQ in
private theorem embedded_loop_lipschitz {N : ℕ}
    (g : SmoothRiemannianMetric I Q) (e : SmoothLoopEmbedding (I := I) (Q := Q) N)
    (γ : DifferentialGeometry.RicciFlow.Surgery.Topology.ContinuousFreeLoop Q) (hlip : IsLipschitzLoop g γ) :
    ∃ L : ℝ≥0, LipschitzWith L (e.map ∘ loopLift γ) := by
  have hquot : LipschitzWith 1 (fun t : ℝ => (t : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  obtain ⟨C, hC, hbound⟩ := exists_pos_derivative_bound g e.map (e.smooth.of_le (by simp))
  let Cn : ℝ≥0 := ⟨C, hC.le⟩
  have hCn : ENNReal.ofReal C = (Cn : ℝ≥0∞) := by
    rw [ENNReal.coe_nnreal_eq]
    rfl
  obtain ⟨L, hL⟩ := hlip
  have hlip : LipschitzWith (Cn * L) (e.map ∘ loopLift γ) := by
    intro x y
    have hq : edist (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) ≤
        edist x y := by
      simpa only [ENNReal.coe_one, one_mul] using hquot x y
    change edist (e.map (γ (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)))
      (e.map (γ (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle))) ≤ _
    calc
      _ ≤ ENNReal.ofReal C * riemannianEDistOf g (γ (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle))
          (γ (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) :=
        edist_le_of_derivative_bound g e.map (e.smooth.of_le (by simp)) hC (fun q v => by
          rw [norm_tangentSpace_vectorSpace]
          exact hbound q v) _ _
      _ ≤ ENNReal.ofReal C * ((L : ℝ≥0∞) *
          edist (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) :=
        mul_le_mul' le_rfl (hL _ _)
      _ ≤ ENNReal.ofReal C * ((L : ℝ≥0∞) * edist x y) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hq)
      _ = _ := by rw [hCn, ENNReal.coe_mul, mul_assoc]
  exact ⟨Cn * L, hlip⟩

omit connectedQ in
private theorem aemeasurable_loopSpeed_actual (g : SmoothRiemannianMetric I Q)
    (γ : DifferentialGeometry.RicciFlow.Surgery.Topology.ContinuousFreeLoop Q) (hlip : IsLipschitzLoop g γ) :
    AEMeasurable (fun t : ℝ => Real.sqrt (g.inner (loopLift γ t)
      (loopVelocity (I := I) γ t) (loopVelocity (I := I) γ t)))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hc : Continuous (loopLift γ) := γ.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hd := ae_mdifferentiable_loopLift g γ hlip
  have hμ : (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1) =
      volume.restrict (Ioo (0 : ℝ) 1) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc : Ioo (0 : ℝ) 1 =ᵐ[volume] Icc 0 1).symm
  rw [hμ] at hd ⊢
  have hm := aemeasurable_metricQuad_mfderiv g isOpen_Ioo (loopLift γ) hc.continuousOn hd (1 : ℝ)
  simpa only [loopVelocity] using hm.sqrt

omit connectedQ in
theorem integrable_loopSpeed (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hlip : IsLipschitzLoop g γ) :
    IntegrableOn (fun t : ℝ => Real.sqrt (g.inner (loopLift γ t)
      (loopVelocity (I := I) γ t) (loopVelocity (I := I) γ t))) (Icc (0 : ℝ) 1) := by
  obtain ⟨N, ⟨e⟩⟩ := smoothLoopEmbedding_exists (I := I) (Q := Q)
  obtain ⟨C, hC, hbound⟩ := smoothLoopEmbedding_inverse_derivative_bound g e
  obtain ⟨L, hL⟩ := embedded_loop_lipschitz g e γ hlip
  have hi : IntegrableOn (fun _ : ℝ => C * (L : ℝ)) (Icc (0 : ℝ) 1) :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  apply hi.mono_nonneg (aemeasurable_loopSpeed_actual g γ hlip).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  filter_upwards [ae_mdifferentiable_loopLift g γ hlip] with t ht
  let V : ℝ →L[ℝ] TangentSpace I (loopLift γ t) := mfderiv 𝓘(ℝ, ℝ) I (loopLift γ) t
  have hchain : (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e.map (loopLift γ t)).comp V =
      fderiv ℝ (e.map ∘ loopLift γ) t := by
    have h := mfderiv_comp t ((e.smooth.mdifferentiable (by simp)) _) ht
    rw [mfderiv_eq_fderiv] at h
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ)
      (e.map (loopLift γ t)) (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm v))) h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using! hv.symm
  have hnorm : ‖fderiv ℝ (e.map ∘ loopLift γ) t‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
  change Real.sqrt (g.inner (loopLift γ t) (V 1) (V 1)) ≤ C * (L : ℝ)
  have h := hbound (loopLift γ t) (V 1)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  have heval := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) => A 1) hchain
  rw [show mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e.map (loopLift γ t) (V 1) =
    fderiv ℝ (e.map ∘ loopLift γ) t 1 from heval]
  calc
    _ ≤ ‖fderiv ℝ (e.map ∘ loopLift γ) t‖ * ‖(1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (L : ℝ) := by simpa only [norm_one, mul_one] using hnorm

omit [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem subsingleton_of_subsingleton_model (I : ModelWithCorners ℝ E H) (h : Subsingleton E) :
    Subsingleton H := by
  refine ⟨fun a b => ?_⟩
  have h1 : (I : H → E) a = (I : H → E) b := @Subsingleton.elim E h _ _
  have h2 : I.invFun ((I : H → E) a) = I.invFun ((I : H → E) b) := congrArg _ h1
  rw [show I.invFun ((I : H → E) a) = a from by simp [I.left_inv a],
    show I.invFun ((I : H → E) b) = b from by simp [I.left_inv b]] at h2
  exact h2

omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
def curveSpeed (g : SmoothRiemannianMetric I Q) (γ : ℝ → Q) (t : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))

omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem curveSpeed_nonneg (g : SmoothRiemannianMetric I Q) (γ : ℝ → Q) (t : ℝ) :
    0 ≤ curveSpeed g γ t := Real.sqrt_nonneg _

omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem loopLength_eq_integral_curveSpeed (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) :
    loopLength g γ = ∫ t in Icc (0 : ℝ) 1, curveSpeed g (loopLift γ) t := rfl

omit compactQ connectedQ in
theorem abs_deriv_le_curveSpeed_of_edist_bound (g : SmoothRiemannianMetric I Q)
    {γ : ℝ → Q} {ν : ℝ → ℝ} {x : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ x) (hν : DifferentiableAt ℝ ν x)
    (hbound : ∀ y, |ν y - ν x| ≤ (riemannianEDistOf g (γ x) (γ y)).toReal) :
    |deriv ν x| ≤ curveSpeed g γ x := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton H :=
      subsingleton_of_subsingleton_model I (Module.finrank_zero_iff.mp hdim)
    have hlocal : γ =ᶠ[𝓝 x] (fun _ => γ x) := by
      filter_upwards [hγ.continuousAt
        ((chartAt H (γ x)).open_source.mem_nhds (mem_chart_source H (γ x)))] with y hy
      exact (chartAt H (γ x)).injOn hy (mem_chart_source H (γ x))
        (@Subsingleton.elim H hsub _ _)
    have hconst : ν =ᶠ[𝓝 x] (fun _ => ν x) := by
      filter_upwards [hlocal] with y hy
      have h := hbound y
      rw [hy, riemannianEDistOf_self, ENNReal.toReal_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    rw [hconst.deriv_eq, deriv_const, abs_zero]
    exact curveSpeed_nonneg g γ x
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
    have h := DifferentialGeometry.Geometry.metric_differential_le_of_edist_le
      (I := I) (M := Q) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (V := ℝ)
      (g := g) (h := DifferentialGeometry.Geometry.standardEuclideanMetric ℝ)
      (u := γ) (v := ν) (L := 1) hγ hν.mdifferentiableAt (fun y => by
        rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric,
          edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul, abs_sub_comm]
        exact (ENNReal.ofReal_le_ofReal (hbound y)).trans ENNReal.ofReal_toReal_le) (1 : ℝ)
    change DifferentialGeometry.Geometry.riemannianCurveSpeed
      (DifferentialGeometry.Geometry.standardEuclideanMetric ℝ) ν x ≤
      (1 : ℝ≥0) * curveSpeed g γ x at h
    simpa only [DifferentialGeometry.Geometry.riemannianCurveSpeed_real,
      NNReal.coe_one, one_mul] using h

omit compactQ connectedQ in
theorem curveSpeed_le_abs_deriv_of_edist_upper_bound (g : SmoothRiemannianMetric I Q)
    {γ : ℝ → Q} {ν : ℝ → ℝ} {x : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ x) (hν : DifferentiableAt ℝ ν x)
    (hbound : ∀ y, riemannianEDistOf g (γ x) (γ y) ≤ ENNReal.ofReal |ν y - ν x|) :
    curveSpeed g γ x ≤ |deriv ν x| := by
  by_cases hdim : Module.finrank ℝ E = 0
  · let : Subsingleton E := Module.finrank_zero_iff.mp hdim
    let : Subsingleton (TangentSpace I (γ x)) := ‹Subsingleton E›
    have hz : mfderiv 𝓘(ℝ, ℝ) I γ x (1 : ℝ) = (0 : TangentSpace I (γ x)) :=
      Subsingleton.elim _ _
    have hzero : curveSpeed g γ x = 0 := by
      unfold curveSpeed
      rw [hz]
      simp
    rw [hzero]
    exact abs_nonneg _
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    let : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
    have h := DifferentialGeometry.Geometry.metric_differential_le_of_edist_le
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (J := I) (N := Q) (V := ℝ)
      (g := DifferentialGeometry.Geometry.standardEuclideanMetric ℝ) (h := g)
      (u := ν) (v := γ) (L := 1) hν.mdifferentiableAt hγ (fun y => by
        rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric,
          edist_dist, Real.dist_eq, ENNReal.coe_one, one_mul, abs_sub_comm]
        exact hbound y) (1 : ℝ)
    change curveSpeed g γ x ≤
      (1 : ℝ≥0) * DifferentialGeometry.Geometry.riemannianCurveSpeed
        (DifferentialGeometry.Geometry.standardEuclideanMetric ℝ) ν x at h
    simpa only [DifferentialGeometry.Geometry.riemannianCurveSpeed_real,
      NNReal.coe_one, one_mul] using h

omit finiteDimensionalE boundarylessI t2Q compactQ connectedQ in
theorem abs_toReal_riemannianEDistOf_sub_le (g : SmoothRiemannianMetric I Q) (p : Q) {x y : Q}
    (hpx : riemannianEDistOf g p x ≠ ⊤) (hpy : riemannianEDistOf g p y ≠ ⊤)
    (hxy : riemannianEDistOf g x y ≠ ⊤) :
    |(riemannianEDistOf g p x).toReal - (riemannianEDistOf g p y).toReal| ≤
      (riemannianEDistOf g x y).toReal := by
  have hyx : riemannianEDistOf g y x ≠ ⊤ := by
    rwa [DifferentialGeometry.riemannianEDistOf_comm g x y] at hxy
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := DifferentialGeometry.riemannianEDistOf_toReal_triangle g p y x hpy hyx
    have hc : (riemannianEDistOf g y x).toReal = (riemannianEDistOf g x y).toReal := by
      rw [← DifferentialGeometry.riemannianEDistOf_comm g x y]
    linarith [h, hc]
  · have h := DifferentialGeometry.riemannianEDistOf_toReal_triangle g p x y hpx hxy
    linarith

omit compactQ connectedQ in
theorem riemannianEDistOf_le_integral_curveSpeed (g : SmoothRiemannianMetric I Q)
    {γ : ℝ → Q} {C : ℝ≥0} {a b : ℝ}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (hint : IntervalIntegrable (curveSpeed g γ) volume a b)
    (hmd : ∀ᵐ t ∂volume.restrict (Icc a b), MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hab : a ≤ b) :
    (riemannianEDistOf g (γ a) (γ b)).toReal ≤ ∫ t in a..b, curveSpeed g γ t := by
  have hfin : ∀ x y : ℝ, riemannianEDistOf g (γ x) (γ y) ≠ ⊤ := fun x y =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      (by simpa only [edist_dist, Real.dist_eq] using hγ x y)
  have hsplit : ∀ x y : ℝ, (riemannianEDistOf g (γ x) (γ y)).toReal ≤ (C : ℝ) * |x - y| :=
    fun x y => by
      have hle : riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y := hγ x y
      have hne : ((C : ℝ≥0∞) * edist x y) ≠ ⊤ := by
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
      refine (ENNReal.toReal_mono hne hle).trans_eq ?_
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist, Real.dist_eq,
        ENNReal.toReal_ofReal (abs_nonneg _)]
  let ν : ℝ → ℝ := fun t => (riemannianEDistOf g (γ a) (γ t)).toReal
  have hν : LipschitzWith C ν := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact (abs_toReal_riemannianEDistOf_sub_le g (γ a) (hfin a x) (hfin a y)
      (hfin x y)).trans (hsplit x y)
  have hνac := hν.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  have hae : deriv ν ≤ᵐ[volume.restrict (Icc a b)] curveSpeed g γ := by
    filter_upwards [ae_restrict_of_ae hν.ae_differentiableAt_real, hmd] with t hdt hγt
    refine (le_abs_self _).trans (abs_deriv_le_curveSpeed_of_edist_bound g hγt hdt ?_)
    intro y
    rw [abs_sub_comm]
    exact abs_toReal_riemannianEDistOf_sub_le g (γ a) (hfin a t) (hfin a y) (hfin t y)
  have hmono := intervalIntegral.integral_mono_ae_restrict hab hνac.intervalIntegrable_deriv
    hint hae
  rw [hνac.integral_deriv_eq_sub] at hmono
  simpa only [ν, riemannianEDistOf_self, ENNReal.toReal_zero, sub_zero] using hmono

omit connectedQ in
private theorem loopLength_le_riemannianCurveVariation_aux (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hlip : IsLipschitzLoop g γ) :
    CurveVariation.riemannianCurveLength g (loopLift γ) 0 1 ≤
      ENNReal.ofReal (loopLength g γ) := by
  obtain ⟨L, hL⟩ := hlip
  have hlip' : IsLipschitzLoop g γ := ⟨L, hL⟩
  have hquot : LipschitzWith 1 (fun t : ℝ => (t : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have hγC : ∀ x y : ℝ,
      riemannianEDistOf g (loopLift γ x) (loopLift γ y) ≤ (L : ℝ≥0∞) * edist x y :=
    fun x y => (hL (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)).trans
      (mul_le_mul' le_rfl (by simpa using hquot.edist_le_mul x y))
  have hint01 : IntervalIntegrable (curveSpeed g (loopLift γ)) volume 0 1 := by
    have h : IntegrableOn (curveSpeed g (loopLift γ)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integrable_loopSpeed g γ hlip'
    exact h.intervalIntegrable
  have hmd01 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (loopLift γ) t := ae_mdifferentiable_loopLift g γ hlip'
  have hintsub : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (curveSpeed g (loopLift γ)) volume x y := by
    intro x y hx hy
    refine hint01.mono_set ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro t ht
    simp only [Set.uIcc, Set.mem_Icc] at ht
    exact ⟨le_trans (le_min hx.1 hy.1) ht.1, le_trans ht.2 (max_le hx.2 hy.2)⟩
  have hmdsub : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      ∀ᵐ t ∂volume.restrict (Icc x y), MDifferentiableAt 𝓘(ℝ, ℝ) I (loopLift γ) t :=
    fun x y hx hy => ae_restrict_of_ae_restrict_of_subset
      (show Icc x y ⊆ Icc (0 : ℝ) 1 from
        fun t ht => ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩) hmd01
  let v : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, curveSpeed g (loopLift γ) s
  have hv : MonotoneOn v (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hintsub 0 x ⟨le_rfl, by norm_num⟩ hx) (hintsub x y hx hy)
    have hnn : 0 ≤ ∫ s in x..y, curveSpeed g (loopLift γ) s :=
      intervalIntegral.integral_nonneg_of_forall hxy fun s => curveSpeed_nonneg g (loopLift γ) s
    simp only [v] at hadd ⊢
    linarith
  have h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
      riemannianEDistOf g (loopLift γ y) (loopLift γ x) ≤ ENNReal.ofReal (v y - v x) := by
    intro x hx y hy hxy
    have hfin : riemannianEDistOf g (loopLift γ x) (loopLift γ y) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
        (by simpa only [edist_dist, Real.dist_eq] using hγC x y)
    have hpoint := riemannianEDistOf_le_integral_curveSpeed g hγC (hintsub x y hx hy)
      (hmdsub x y hx hy) hxy
    have hvxy : v y - v x = ∫ s in x..y, curveSpeed g (loopLift γ) s := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hintsub 0 x ⟨le_rfl, by norm_num⟩ hx) (hintsub x y hx hy)
      simp only [v]
      linarith
    calc riemannianEDistOf g (loopLift γ y) (loopLift γ x)
        = riemannianEDistOf g (loopLift γ x) (loopLift γ y) :=
          DifferentialGeometry.riemannianEDistOf_comm g (loopLift γ y) (loopLift γ x)
      _ = ENNReal.ofReal ((riemannianEDistOf g (loopLift γ x) (loopLift γ y)).toReal) :=
          (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal (∫ s in x..y, curveSpeed g (loopLift γ) s) :=
          ENNReal.ofReal_le_ofReal hpoint
      _ = ENNReal.ofReal (v y - v x) := by rw [hvxy]
  have hmain := DifferentialGeometry.riemannianCurveVariation_le_of_edist_le_sub g (loopLift γ) (by norm_num) hv h
  have hv0 : v 0 = 0 := by simp only [v, intervalIntegral.integral_same]
  have hv1 : v 1 = loopLength g γ := by
    simp only [v, loopLength, curveSpeed, loopVelocity,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_Icc_eq_integral_Ioc.symm
  rwa [hv0, hv1, sub_zero] at hmain

omit connectedQ in
private theorem ofReal_loopLength_le_riemannianCurveVariation_aux (g : SmoothRiemannianMetric I Q)
    (γ : ContinuousFreeLoop Q) (hlip : IsLipschitzLoop g γ) :
    ENNReal.ofReal (loopLength g γ) ≤
      CurveVariation.riemannianCurveLength g (loopLift γ) 0 1 := by
  let : RiemannianBundle (TangentSpace I : Q → Type _) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let : PseudoEMetricSpace Q := .ofRiemannianMetric I Q
  obtain ⟨L, hL⟩ := hlip
  have hlip' : IsLipschitzLoop g γ := ⟨L, hL⟩
  have hquot : LipschitzWith 1 (fun t : ℝ => (t : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm
  have hlift : LipschitzWith L (loopLift γ) := fun x y =>
    (hL (x : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle) (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Circle)).trans
      (mul_le_mul' le_rfl (by simpa using hquot.edist_le_mul x y))
  have hV : LipschitzWith L (variationOnFromTo (loopLift γ) univ 0) :=
    DifferentialGeometry.Analysis.lipschitz_variationOnFromTo hlift 0
  have hVmono : Monotone (variationOnFromTo (loopLift γ) univ 0) := fun x y hxy =>
    variationOnFromTo.monotoneOn (hlift.locallyBoundedVariationOn univ) (mem_univ 0)
      (mem_univ x) (mem_univ y) hxy
  have hV0 : variationOnFromTo (loopLift γ) univ 0 0 = 0 :=
    variationOnFromTo.self (loopLift γ) univ 0
  have hV1 : variationOnFromTo (loopLift γ) univ 0 1 =
      (eVariationOn (loopLift γ) (Icc (0 : ℝ) 1)).toReal := by
    simp only [variationOnFromTo, ite_eq_left (by norm_num : (0 : ℝ) ≤ 1), univ_inter]
  have hint01 : IntervalIntegrable (curveSpeed g (loopLift γ)) volume 0 1 := by
    have h : IntegrableOn (curveSpeed g (loopLift γ)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact integrable_loopSpeed g γ hlip'
    exact h.intervalIntegrable
  have hvac := hV.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1)
  have hae : curveSpeed g (loopLift γ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      deriv (variationOnFromTo (loopLift γ) univ 0) := by
    filter_upwards [ae_mdifferentiable_loopLift g γ hlip',
      ae_restrict_of_ae hV.ae_differentiableAt_real] with t ht hVt
    refine (curveSpeed_le_abs_deriv_of_edist_upper_bound g ht hVt ?_).trans_eq
      (abs_of_nonneg (Monotone.deriv_nonneg hVmono))
    intro y
    rw [abs_sub_comm]
    exact DifferentialGeometry.Analysis.edist_le_ofReal_variationOnFromTo hlift 0 t y
  have hle := intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1)
    hint01 hvac.intervalIntegrable_deriv hae
  rw [hvac.integral_deriv_eq_sub, hV0, hV1, sub_zero] at hle
  have hloop : loopLength g γ = ∫ t in (0 : ℝ)..1, curveSpeed g (loopLift γ) t := by
    simp only [loopLength, curveSpeed, loopVelocity,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact integral_Icc_eq_integral_Ioc
  rw [hloop]
  calc ENNReal.ofReal (∫ t in (0 : ℝ)..1, curveSpeed g (loopLift γ) t)
      ≤ ENNReal.ofReal ((eVariationOn (loopLift γ) (Icc (0 : ℝ) 1)).toReal) :=
        ENNReal.ofReal_le_ofReal hle
    _ = eVariationOn (loopLift γ) (Icc (0 : ℝ) 1) :=
        ENNReal.ofReal_toReal
          (DifferentialGeometry.Analysis.eVariationOn_Icc_ne_top_of_lipschitz hlift 0 1)
    _ = CurveVariation.riemannianCurveLength g (loopLift γ) 0 1 := rfl


end DifferentialGeometry.Geometry.Metric.CurveVariation

namespace DifferentialGeometry.Geometry

theorem _root_.DifferentialGeometry.loopLength_eq_riemannianCurveVariation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q]
    (g : SmoothRiemannianMetric I Q) (γ : DifferentialGeometry.RicciFlow.Surgery.Topology.ContinuousFreeLoop Q)
    (hlip : DifferentialGeometry.RicciFlow.Extinction.Width.IsLipschitzLoop g γ) :
    ENNReal.ofReal (DifferentialGeometry.RicciFlow.Extinction.Width.loopLength g γ) =
      riemannianCurveVariation g
        (DifferentialGeometry.RicciFlow.Extinction.Width.loopLift γ) 0 1 := by
  exact le_antisymm
    (DifferentialGeometry.Geometry.Metric.CurveVariation.ofReal_loopLength_le_riemannianCurveVariation_aux
      g γ hlip)
    (DifferentialGeometry.Geometry.Metric.CurveVariation.loopLength_le_riemannianCurveVariation_aux
      g γ hlip)

end DifferentialGeometry.Geometry
