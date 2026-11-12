module

public import DifferentialGeometry.Geometry.Metric.ChartMeasure
public import DifferentialGeometry.Geometry.Measure.Chart.GramOperator

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousOn_chartDensity_of_continuousOn_chartGram
    {D' : RealTimeInterval} (G : MetricConnectionFamilyOn (I := I) (M := M) D')
    (x : M) {S : Set (ℝ × E)} (hG : ContinuousOn (chartGramOp G x) S) :
    ContinuousOn (fun z : ℝ × E =>
      chartDensity (G.metric z.1) x ((extChartAt I x).symm z.2)) S := by
  classical
  let e := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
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

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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
        riemannianVolumeMeasure (I := I) (M := M) g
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
      Measure.smul_apply, smul_eq_mul] at hm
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

end

end DifferentialGeometry.Geometry.Metric
