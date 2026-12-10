module

public import DifferentialGeometry.Geometry.Metric.ChartMeasure
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.GramOperator
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Metric.LocalChartDistance

@[expose] public section

noncomputable section

open Set Filter
open scoped Manifold ContDiff Matrix.Norms.Elementwise Topology

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Analysis.Integration.Measure.Chart

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousOn_chartDensity_of_continuousOn_chartGram
    {D' : Analysis.TimeInterval.RealTimeInterval} (G : Family.MetricConnectionFamilyOn (I := I) (M := M) D')
    (x : M) {S : Set (ℝ × E)} (hG : ContinuousOn (Operator.Family.Gram.chartGramOp G x) S) :
    ContinuousOn (fun z : ℝ × E =>
      chartDensity (G.metric z.1) x ((extChartAt I x).symm z.2)) S := by
  classical
  let e := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let density : (E →L[ℝ] E) → ℝ := fun A =>
    Real.sqrt (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
      inner ℝ (A (e i)) (e j)).det
  have hmatrix : Continuous (fun A : E →L[ℝ] E =>
      Matrix.of fun i j : Fin (Module.finrank ℝ E) => inner ℝ (A (e i)) (e j)) :=
    continuous_matrix fun i j =>
      (continuous_id.clm_apply continuous_const).inner continuous_const
  have hd : Continuous density := Real.continuous_sqrt.comp hmatrix.matrix_det
  have hc := hd.comp_continuousOn hG
  simpa only [density, Function.comp_def, e, chartDensity_eq_sqrt_det_chartGramOp] using hc

end

section

open _root_.Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open scoped Manifold ContDiff ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem normalizedChart_compact_volume_lower [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M)
    {S : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hS : IsCompact S)
    {a : ℝ} (ha : 0 ≤ a)
    (hSt : ∀ v ∈ S, extChartAt I p p + (metricChartEuclideanEquiv g p).symm v ∈
      (extChartAt I p).target)
    (hdens : ∀ v ∈ S, a * chartDensity g p p ≤ chartDensity g p
      ((extChartAt I p).symm (extChartAt I p p +
        (metricChartEuclideanEquiv g p).symm v))) :
    ENNReal.ofReal a * (volume : Measure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) S ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
          ((fun v => (extChartAt I p).symm (extChartAt I p p +
            (metricChartEuclideanEquiv g p).symm v)) '' S) := by
  let A := metricChartEuclideanEquiv g p
  let cp := extChartAt I p p
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E := fun v => cp + A.symm v
  let T := f '' S
  have hT : IsCompact T := hS.image (continuous_const.add A.symm.continuous)
  have hTt : T ⊆ (extChartAt I p).target := by
    rintro y ⟨v, hv, rfl⟩
    exact hSt v hv
  have hμ : ENNReal.ofReal (chartDensity g p p) * modelHaar (E := E) T = volume S := by
    have hm := congrArg (fun μ : Measure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => μ S)
        (map_metricChartEuclideanEquiv_density_haar g p)
    rw [Measure.map_apply A.continuous.measurable hS.measurableSet,
      smul_apply, smul_eq_mul] at hm
    have hpre : A ⁻¹' S = A.symm '' S := by
      ext y
      constructor
      · intro hy
        exact ⟨A y, hy, A.symm_apply_apply y⟩
      · rintro ⟨v, hv, rfl⟩
        simpa only [mem_preimage, A.apply_symm_apply] using hv
    have ht : T = (fun y : E => -cp + y) ⁻¹' (A.symm '' S) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, by simp only [f, neg_add_cancel_left]⟩
      · rintro ⟨v, hv, heq⟩
        refine ⟨v, hv, ?_⟩
        change cp + A.symm v = y
        rw [heq]
        simp only [add_neg_cancel_left]
    rw [ht, measure_preimage_add, ← hpre]
    exact hm
  have hlow : ENNReal.ofReal (a * chartDensity g p p) * modelHaar (E := E) T ≤
      ∫⁻ y in T, ENNReal.ofReal (chartDensity g p ((extChartAt I p).symm y))
        ∂modelHaar (E := E) := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hT.measurableSet] with y hy
    rcases hy with ⟨v, hv, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hdens v hv)
  rw [ENNReal.ofReal_mul ha, mul_assoc, hμ] at hlow
  have himage : ((extChartAt I p).symm '' T) =
      (fun v => (extChartAt I p).symm (cp + A.symm v)) '' S := by
    ext x
    constructor
    · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨f v, ⟨v, hv, rfl⟩, rfl⟩
  rw [← volume_inverseChart_compact_image g p hT hTt, himage] at hlow
  exact hlow

theorem exists_chart_control (g : SmoothRiemannianMetric I M) (p : M)
    {K a : ℝ} (hK : 1 < K) (ha : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, ‖y - extChartAt I p p‖ < δ → y ∈ range I →
      y ∈ (extChartAt I p).target ∧
      a * chartDensity g p p ≤ chartDensity g p ((extChartAt I p).symm y) ∧
      ∀ v : TangentSpace I p,
        let e := trivializationAt E (TangentSpace I) p
        let x := (extChartAt I p).symm y
        Real.sqrt (g.inner x (e.symmL ℝ x (e.continuousLinearMapAt ℝ p v))
          (e.symmL ℝ x (e.continuousLinearMapAt ℝ p v))) ≤
            K * Real.sqrt (g.inner p v v) := by
  let e := extChartAt I p
  have hdp : 0 < chartDensity g p p :=
    chartDensity_pos g p (mem_baseSet_trivializationAt E (TangentSpace I) p)
  have hdc : ContinuousAt (chartDensity g p) p :=
    (Analysis.Integration.Measure.Riemannian.chartDensity_continuousOn g p).continuousAt
      (show (trivializationAt E (TangentSpace I) p).baseSet ∈ 𝓝 p from
        chart_source_mem_nhds H p)
  have hdnear : ∀ᶠ x in 𝓝 p, a * chartDensity g p p < chartDensity g p x :=
    hdc.eventually (Ioi_mem_nhds (mul_lt_of_lt_one_left hdp ha))
  have hp : e p ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hinv : Tendsto e.symm (𝓝[range I] (e p)) (𝓝 p) := by
    rw [← nhdsWithin_extChartAt_target_eq (I := I) p]
    have hh := continuousOn_extChartAt_symm (I := I) p (e p) hp
    change Tendsto e.symm (𝓝[e.target] (e p)) (𝓝 (e.symm (e p))) at hh
    rw [e.left_inv (mem_extChartAt_source p)] at hh
    exact hh
  have htnear : ∀ᶠ y in 𝓝[range I] (e p), y ∈ e.target := by
    rw [← nhdsWithin_extChartAt_target_eq (I := I) p]
    exact self_mem_nhdsWithin
  have hnear := htnear.and (hinv.eventually (hdnear.and
    (eventually_tangent_transport_le g p hK)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyr
  have h := hsub ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hy, hyr⟩
  exact ⟨h.1, h.2.1.le, h.2.2.2.2⟩

end

end DifferentialGeometry.Geometry.Metric
