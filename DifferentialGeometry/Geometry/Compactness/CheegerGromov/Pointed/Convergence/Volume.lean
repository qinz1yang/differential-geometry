module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackPartial
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
public import DifferentialGeometry.Analysis.Integration.Measure.MetricConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

local instance instMeasurableSpaceM (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩

theorem PointedRiemannianConvergenceMaps.tendsto_setLIntegral_image
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    {K : Set P.M} (hK : IsCompact K)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ᶠ i in atTop, ∀ x ∈ K, fs (phi i) (Phi.map i x) ≤ B)
    (hlim : ∀ x ∈ K, Tendsto (fun i => fs (phi i) (Phi.map i x)) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫⁻ y in Phi.map i '' K, fs (phi i) y
      ∂riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M) (X.obj (phi i)).metric)
      atTop (𝓝 (∫⁻ x in K, f x ∂riemannianVolumeMeasure (I := I) (M := P.M) P.metric)) := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨N, hN⟩ := Phi.source_subset hK'
  have hsrc (i : ℕ) : K' ⊆ (Phi.partialDiffeomorph (i + N)).source := hN (i + N) (by omega)
  choose gs hgs using fun i => DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.exists_smooth_riemannian_metric_eq_pullback_on_compact
    (Phi.partialDiffeomorph (i + N)) hK' (hsrc i) (X.obj (phi (i + N))).metric P.metric
  let U : Opens P.M := ⟨interior K', isOpen_interior⟩
  have hU (i : ℕ) : (U : Set P.M) ⊆ (Phi.partialDiffeomorph (i + N)).source :=
    interior_subset.trans (hsrc i)
  have hmetric : TendstoUniformlyOn (fun i x => DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0 (gs i) P.metric P.metric x)
      (fun _ => 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := C.converges K hK 0 ε hε
    filter_upwards [eventually_ge_atTop k] with i hi
    have hb := (hk (i + N) (by omega)).2
    rw [hcanonical (i + N), canonicalSourceData_derivNormSupOn_eq_of_pullback
      Phi (i + N) (gs i) K U 0 U.isOpen hKK' (hU i)
      (fun x hx v w => hgs i x (interior_subset hx) v w)] at hb
    intro x hx
    have hn : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0 (gs i) P.metric P.metric x := Real.sqrt_nonneg _
    have hp := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hK (a := 0) (p := 0) le_rfl
      (gs i) P.metric P.metric (x := x) hx
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using hp.trans_lt hb
  let μ := riemannianVolumeMeasure (I := I) (M := P.M) P.metric
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hfs : ∀ᶠ i in atTop, AEMeasurable
      (fun x => fs (phi (i + N)) (Phi.map (i + N) x)) (μ.restrict K) := by
    apply Eventually.of_forall
    intro i
    apply (hmeas _).comp_aemeasurable
    exact ((Phi.partialDiffeomorph (i + N)).contMDiffOn_toFun.continuousOn.mono
      (hKK'.trans (hU i))).aemeasurable hK.measurableSet
  have hb : ∀ᶠ i in atTop, ∀ᵐ x ∂μ.restrict K,
      fs (phi (i + N)) (Phi.map (i + N) x) ≤ B := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hbound] with i hi
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hi x hx
  have hfin : ∫⁻ _ in K, B ∂μ ≠ ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top hB hK.measure_lt_top.ne
  have hl : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun i => fs (phi (i + N)) (Phi.map (i + N) x)) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hlim x hx).comp (tendsto_add_atTop_nat N)
  have hd := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm gs P.metric
    hK.measurableSet hmetric (fun _ => B) hfs hb hfin hl
  rw [← tendsto_add_atTop_iff_nat N]
  apply hd.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  exact (Analysis.Integration.Measure.setLIntegral_image_partialDiffeomorph (Phi.partialDiffeomorph (i + N))
    (gs i) (X.obj (phi (i + N))).metric U (hU i)
    (fun x hx v w => hgs i x (interior_subset hx) v w)
    hK.measurableSet hKK' (fs (phi (i + N)))).symm

theorem PointedRiemannianConvergenceMaps.lintegral_eq_of_tendsto_of_tightness
    [NeZero (Module.finrank ℝ E)]
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : MetricComplete P)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞}
    (hbound : ∀ K : Set P.M, IsCompact K → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, fs (phi i) (Phi.map i x) ≤ B)
    (hlim : ∀ x, Tendsto (fun i => fs (phi i) (Phi.map i x)) atTop (𝓝 (f x)))
    {b : ℝ≥0∞}
    (htotal : Tendsto (fun i => ∫⁻ x, fs (phi i) x
      ∂riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M) (X.obj (phi i)).metric)
      atTop (𝓝 b))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ i in atTop,
      ∫⁻ x in (riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint R)ᶜ,
        fs (phi i) x
        ∂riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M) (X.obj (phi i)).metric ≤ ε) :
    ∫⁻ x, f x ∂riemannianVolumeMeasure (I := I) (M := P.M) P.metric = b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ν := riemannianVolumeMeasure (I := I) (M := P.M) P.metric
  let μ (i : ℕ) :=
    riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
  have hlocal (K : Set P.M) (hK : IsCompact K) :
      Tendsto (fun i => ∫⁻ x in Phi.map i '' K, fs (phi i) x ∂μ (phi i)) atTop
        (𝓝 (∫⁻ x in K, f x ∂ν)) := by
    obtain ⟨B, hB, hb⟩ := hbound K hK
    exact Phi.tendsto_setLIntegral_image C hcanonical hK fs hmeas hB hb (fun x _ => hlim x)
  have htight' : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : Set P.M, IsCompact K ∧ ∀ᶠ i in atTop,
        (∫⁻ x, fs (phi i) x ∂μ (phi i)) ≤
          (∫⁻ x in Phi.map i '' K, fs (phi i) x ∂μ (phi i)) + ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := htight ε hε
    let K := riemannianClosedBallOf P.metric P.basepoint (2 * R + 1)
    have hK : IsCompact K := by
      let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
      have hcomp : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hcomplete⟩
      exact hcomp.closedEBall_isCompact _ _
    refine ⟨K, hK, ?_⟩
    have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
      intro i
      rw [hcanonical]
      rfl
    have hcapture := Phi.eventually_ball_subset_image_closed_ball C href hcomplete P.basepoint
      (A := R) (L := 2) (R := 2 * R + 1) (by norm_num) (by linarith)
    filter_upwards [hcapture, hR] with i hi hRi
    have hcompactImage : IsCompact (Phi.map i '' K) :=
      hK.image_of_continuousOn ((Phi.partialDiffeomorph i).contMDiffOn_toFun.continuousOn.mono hi.1)
    rw [← lintegral_add_compl _ hcompactImage.measurableSet]
    apply add_le_add le_rfl
    have hball : riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint R ⊆
        Phi.map i '' K := by
      simpa only [PointedRiemannianConvergenceMaps.map, Phi.basepoint_map] using hi.2
    exact (lintegral_mono_set (compl_subset_compl.mpr hball)).trans hRi
  exact MeasureTheory.tendsto_lintegral_of_local_uniform_and_tight
    (fun i => μ (phi i)) (fun i => fs (phi i)) (fun i K => Phi.map i '' K)
    ν f hlocal htight' htotal

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
