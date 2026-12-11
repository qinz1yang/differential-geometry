module

public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
public import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
public import DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.SmoothMul
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.WeakChartTest
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic

open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] in
private lemma tsupport_chartPullback_subset [T2Space M]
    (α : M) {ψ : Eucl → ℝ} (hψ : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) α) :
    tsupport (Chart.chartPullback I α ψ) ⊆ (chartAt H α).source := by
  have htarget : (toEuclidean (E := E)).symm '' tsupport ψ ⊆ (extChartAt I α).target := by
    rintro y ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hsupp hz
    rw [← hwz, ContinuousLinearEquiv.symm_apply_apply]
    exact hw
  let K := (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' tsupport ψ)
  have hK : IsCompact K :=
    (hψ.image (toEuclidean (E := E)).symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) α).mono htarget)
  have hKsource : K ⊆ (chartAt H α).source := by
    rintro x ⟨y, hy, rfl⟩
    simpa only [extChartAt_source_eq_chartAt_source] using
      (extChartAt I α).map_target (htarget hy)
  apply subset_trans (closure_minimal (t := K) ?_ hK.isClosed) hKsource
  intro x hx
  have hxsource := Chart.support_chartPullback_subset_chartAt_source α ψ hx
  have hxext : x ∈ (extChartAt I α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using hxsource
  have hψx : toEuclidean (extChartAt I α x) ∈ tsupport ψ := by
    apply subset_tsupport ψ
    simpa only [Function.mem_support, Chart.chartPullback_apply_of_mem α ψ hxsource] using hx
  exact ⟨extChartAt I α x,
    ⟨toEuclidean (extChartAt I α x), hψx, ContinuousLinearEquiv.symm_apply_apply _ _⟩,
    (extChartAt I α).left_inv hxext⟩

omit [IsManifold I ∞ M] in
private lemma scalarOnE_chartPullback
    (α : M) (ψ : Eucl → ℝ) {y : E} (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α (Chart.chartPullback I α ψ) y = ψ (toEuclidean y) := by
  have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
  rw [DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE, Chart.chartPullback_apply_of_mem α ψ hyM, (extChartAt I α).right_inv hy]

omit [IsManifold I ∞ M] in
private lemma partialDeriv_scalarOnE_chartPullback [I.Boundaryless]
    (α : M) {ψ : Eucl → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ (extChartAt I α).target) :
    Multilinear.Coordinates.partialDeriv i (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α (Chart.chartPullback I α ψ)) y =
      fderiv ℝ ψ (toEuclidean y) (EuclideanSpace.single i 1) := by
  have heq : DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α (Chart.chartPullback I α ψ) =ᶠ[𝓝 y]
      (fun z => ψ (toEuclidean z)) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hy] with z hz
    exact scalarOnE_chartPullback α ψ hz
  have hd := (hψ.differentiable (by simp) (toEuclidean y)).hasFDerivAt.comp y
    (toEuclidean (E := E)).hasFDerivAt
  rw [Multilinear.Coordinates.partialDeriv, heq.fderiv_eq]
  change fderiv ℝ (ψ ∘ toEuclidean (E := E)) y (Multilinear.Coordinates.chartModelBasis E i) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Multilinear.Coordinates.chartModelBasis_apply, ContinuousLinearEquiv.apply_symm_apply]

theorem Lp.HasWeakRiemannianGradLp.hasWeakPartialDeriv_chartPushedRaw
    [CompactSpace M] [T2Space M] [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : Integrable u (riemannianVolumeMeasure I M g))
    (hGn : Integrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    DeGiorgi.HasWeakPartialDeriv i
      (Integration.Measure.Chart.chartPushedRaw I α (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x)))
      (Integration.Measure.Chart.chartPushedRaw I α u) (Chart.chartTargetEuclid (I := I) α) := by
  intro ψ hψ hψc hψs
  have hφ := Chart.chartPullback_contMDiff α hψ hψc hψs
  have hφs := tsupport_chartPullback_subset α hψc hψs
  have hpair := hG.chart_pairing hu hGn α i hφ hφs
  have hmeas : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpres : MeasurePreserving (toEuclidean (E := E)) (Integration.Measure.Chart.modelHaar (E := E)) volume :=
    ⟨hmeas.measurable, Integration.Measure.Chart.map_toEuclidean_modelHaar_eq_volume⟩
  have htransport (F : Eucl → ℝ) :
      (∫ z in Chart.chartTargetEuclid (I := I) α, F z) =
        ∫ y in (extChartAt I α).target, F (toEuclidean y) ∂Integration.Measure.Chart.modelHaar (E := E) :=
    hpres.setIntegral_image_emb hmeas F (extChartAt I α).target
  rw [htransport, htransport]
  have hleft_eq : (∫ y in (extChartAt I α).target,
      Integration.Measure.Chart.chartPushedRaw I α u (toEuclidean y) *
        fderiv ℝ ψ (toEuclidean y) (EuclideanSpace.single i 1) ∂Integration.Measure.Chart.modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target, DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α u y *
        Multilinear.Coordinates.partialDeriv i (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α (Chart.chartPullback I α ψ)) y ∂Integration.Measure.Chart.modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyE : toEuclidean y ∈ Chart.chartTargetEuclid (I := I) α := ⟨y, hy, rfl⟩
    dsimp only
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem α u hyE,
      ContinuousLinearEquiv.symm_apply_apply, partialDeriv_scalarOnE_chartPullback α hψ i hy]
    rfl
  have hright_eq : (∫ y in (extChartAt I α).target,
      Integration.Measure.Chart.chartPushedRaw I α (fun x => g.inner x (G x) (chartBasisVecFiber (I := I) α i x))
        (toEuclidean y) * ψ (toEuclidean y) ∂Integration.Measure.Chart.modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) *
            DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α (Chart.chartPullback I α ψ) y ∂Integration.Measure.Chart.modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyE : toEuclidean y ∈ Chart.chartTargetEuclid (I := I) α := ⟨y, hy, rfl⟩
    dsimp only
    rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem α _ hyE, ContinuousLinearEquiv.symm_apply_apply,
      scalarOnE_chartPullback α ψ hy]
  rw [hleft_eq, hright_eq]
  linarith only [hpair]

end DifferentialGeometry.Analysis.Sobolev.Intrinsic

end

end

section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private lemma memLp_of_withDensity_lower_bound
    {A : Type*} [MeasurableSpace A] {μ : Measure A} {w : A → ℝ≥0∞}
    {s : Set A} (hs : MeasurableSet s) {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hbound : ∀ x ∈ s, c ≤ w x) {f : A → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p (μ.withDensity w))
    (hzero : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : MemLp f p μ := by
  have hmeasure : μ.restrict s ≤ c⁻¹ • μ.withDensity w := by
    rw [← withDensity_indicator_one hs, ← withDensity_smul' c⁻¹ w (by simpa using hc)]
    apply withDensity_mono
    filter_upwards [] with x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      calc
        1 = c⁻¹ * c := (ENNReal.inv_mul_cancel hc hct).symm
        _ ≤ c⁻¹ * w x := mul_le_mul le_rfl (hbound x hx) zero_le zero_le
    · simp only [Set.indicator_of_notMem hx, Pi.smul_apply, smul_eq_mul]
      exact zero_le
  have hlocal : MemLp f p (μ.restrict s) := hf.of_measure_le_smul (by simpa using hc) hmeasure
  apply ((memLp_indicator_iff_restrict hs.nullMeasurableSet).2 hlocal).ae_eq
  filter_upwards [hzero] with x hx
  by_cases hxs : x ∈ s
  · exact Set.indicator_of_mem hxs f
  · rw [Set.indicator_of_notMem hxs, hx hxs]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem memLp_scalarOnE_of_support [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p (riemannianVolumeMeasure I M g))
    (hsupp : tsupport f ⊆ (chartAt H α).source) :
    MemLp (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f) p
      ((Integration.Measure.Chart.modelHaar (E := E)).restrict (extChartAt I α).target) := by
  classical
  have hzero : ∀ x, x ∉ (chartAt H α).source → f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h))
  have hchart : MemLp f p (Integration.Measure.Chart.chartLocalMeasure g α) := by
    have hlocal : MemLp f p ((Integration.Measure.Chart.chartLocalMeasure g α).restrict (chartAt H α).source) := by
      rw [← Integration.Measure.Chart.volume_restrict_eq g α]
      exact hf.restrict _
    apply ((memLp_indicator_iff_restrict (chartAt H α).open_source.measurableSet.nullMeasurableSet).2 hlocal).ae_eq
    filter_upwards [] with x
    by_cases hx : x ∈ (chartAt H α).source
    · exact Set.indicator_of_mem hx f
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  let ν := (Integration.Measure.Chart.modelHaar (E := E)).restrict (extChartAt I α).target
  let w : E → ℝ≥0∞ := fun y => ENNReal.ofReal (Integration.Measure.Chart.chartDensity g α ((extChartAt I α).symm y))
  have hweighted : MemLp (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f) p (ν.withDensity w) := by
    exact hchart.comp_of_map
      ((aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) α).mono_ac
        (withDensity_absolutelyContinuous ν w))
  let K := (extChartAt I α) '' tsupport f
  obtain ⟨hK, hKT⟩ := Integration.Measure.Chart.image_extChartAt_tsupport_compact_subset_target (I := I) hsupp
  have hzeroK : ∀ᵐ y ∂ν, y ∉ K → DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f y = 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := I) α)] with y hy
    intro hyK
    change f ((extChartAt I α).symm y) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hfK
    apply hyK
    exact ⟨(extChartAt I α).symm y, hfK, (extChartAt I α).right_inv hy⟩
  by_cases hKne : K.Nonempty
  · obtain ⟨c, hc, hbound⟩ := Integration.Measure.Chart.exists_inf_chartDensity_on_compact g α hK hKne hKT
    exact memLp_of_withDensity_lower_bound hK.measurableSet
      (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top
      (fun y hy => ENNReal.ofReal_le_ofReal (hbound y hy)) hweighted hzeroK
  · have hKe : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    apply (MemLp.zero).ae_eq
    filter_upwards [hzeroK] with y hy
    exact (hy (by simp only [hKe, Set.mem_empty_iff_false, not_false_eq_true])).symm

theorem memLp_chartPushedRaw_of_support [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p (riemannianVolumeMeasure I M g))
    (hsupp : tsupport f ⊆ (chartAt H α).source) :
    MemLp (Integration.Measure.Chart.chartPushedRaw I α f) p
      (volume.restrict (Chart.chartTargetEuclid (I := I) α)) := by
  have hmeas : MeasurableEmbedding (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpres : MeasurePreserving (toEuclidean (E := E)) (Integration.Measure.Chart.modelHaar (E := E)) volume :=
    ⟨hmeas.measurable, Integration.Measure.Chart.map_toEuclidean_modelHaar_eq_volume⟩
  unfold Chart.chartTargetEuclid
  rw [← (hpres.restrict_image_emb hmeas (extChartAt I α).target).map_eq,
    hmeas.memLp_map_measure_iff]
  apply (memLp_scalarOnE_of_support g α hf hsupp).ae_eq
  filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target (I := I) α)] with y hy
  have hyE : toEuclidean y ∈ Chart.chartTargetEuclid (I := I) α := ⟨y, hy, rfl⟩
  dsimp only [Function.comp_apply]
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem α f hyE, ContinuousLinearEquiv.symm_apply_apply]
  rfl

end DifferentialGeometry.Analysis.Sobolev.Intrinsic

end

end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic

open DifferentialGeometry.Geometry.Coordinates.Frame
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem Lp.MemW1pIntrinsicLp.memWkpChart [CompactSpace M] [T2Space M] [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : M → ℝ} (hu : MemW1pIntrinsicLp g p u) :
    Chart.MemWkpChart (I := I) 1 p u := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨hu, G₀, hG₀, hGn₀⟩ := hu
  let G : ∀ x : M, TangentSpace I x := fun x => G₀ x
  have hG : HasWeakRiemannianGradLp g u G := hG₀
  intro α
  let ρ : M → ℝ := chartAtlasPOU I M α
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρ := (chartAtlasPOU I M α).contMDiff
  have hρs : tsupport ρ ⊆ (chartAt H α).source := chartAtlasPOU_isSubordinate I M α
  let v : M → ℝ := fun x => ρ x * u x
  let V : ∀ x : M, TangentSpace I x := fun x => ρ x • G x + u x • gradFun (I := I) g ρ x
  obtain ⟨hv, hV, hVn⟩ := hG.smooth_mul_witness hp hu hGn₀ hρ
  have hvs : tsupport v ⊆ (chartAt H α).source :=
    (tsupport_mul_subset_left : tsupport (fun x => ρ x * u x) ⊆ tsupport ρ).trans hρs
  have hVzero : ∀ x, x ∉ tsupport ρ → V x = 0 := by
    intro x hx
    have hρx : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hgrad : gradFun (I := I) g ρ x = 0 :=
      Function.notMem_support.mp (fun h => hx (support_gradFun_subset g ρ h))
    dsimp only [V]
    rw [hρx, hgrad, zero_smul, smul_zero, add_zero]
  obtain ⟨χ, hχ, _hχrange, hχone, hχs⟩ := Sobolev.Manifold.Algebra.exists_chart_cutoff (I := I) α
  have hraw : DeGiorgi.MemW1p p (Integration.Measure.Chart.chartPushedRaw I α v)
      (Chart.chartTargetEuclid (I := I) α) := by
    refine ⟨memLp_chartPushedRaw_of_support g α hv hvs, fun i => ?_⟩
    let T := trivializationAt E (TangentSpace I) α
    have hχT : tsupport χ ⊆ T.baseSet := by
      simpa only [T, TangentBundle.trivializationAt_baseSet] using hχs
    let X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨fun x => χ x • chartBasisVecFiber (I := I) α i x,
        hχ.contMDiffOn.smul_section_of_tsupport T.open_baseSet hχT
          (chartBasisVec_contMDiffOn α i)⟩
    let a : M → ℝ := fun x => g.inner x (V x) (chartBasisVecFiber (I := I) α i x)
    have haeq : (fun x => g.inner x (V x) (X x)) = a := by
      funext x
      by_cases hx : x ∈ tsupport ρ
      · change g.inner x (V x) (χ x • chartBasisVecFiber (I := I) α i x) = _
        rw [hχone x hx, one_smul]
      · dsimp only [a]
        rw [hVzero x hx, map_zero, zero_apply, zero_apply]
    have ha : MemLp a p μ := by
      rw [← haeq]
      exact hV.pairing_memLp hVn X
    have has : tsupport a ⊆ (chartAt H α).source := by
      apply subset_trans (closure_minimal (t := tsupport ρ) ?_ (isClosed_tsupport ρ)) hρs
      intro x hx
      by_contra hxρ
      apply hx
      dsimp only [a]
      rw [hVzero x hxρ, map_zero, zero_apply]
    refine ⟨Integration.Measure.Chart.chartPushedRaw I α a, memLp_chartPushedRaw_of_support g α ha has, ?_⟩
    exact hV.hasWeakPartialDeriv_chartPushedRaw
      (memLp_one_iff_integrable.mp (hv.mono_exponent hp))
      (memLp_one_iff_integrable.mp (hVn.mono_exponent hp)) α i
  apply Euclidean.MemWkp.one_iff_memW1p.mpr
  apply (Euclidean.MemW1p_congr_ae ?_).mp hraw
  filter_upwards [ae_restrict_mem (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) α)] with y hy
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem α v hy]
  rfl

end DifferentialGeometry.Analysis.Sobolev.Intrinsic
