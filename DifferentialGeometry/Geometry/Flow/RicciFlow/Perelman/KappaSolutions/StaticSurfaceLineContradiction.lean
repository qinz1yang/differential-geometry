module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Curvature.PointedSectionalCurvature
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.RiemannianLineLimit
public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.LineRigidity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StaticSurfaceSelectedInjectivity

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

section ScalarNormalization

variable {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

local instance staticSurfaceLimitTopology : TopologicalSpace L.M := L.topology
local instance staticSurfaceLimitCharted : ChartedSpace H L.M := L.charted
local instance staticSurfaceLimitSmooth : IsManifold I ∞ L.M := L.smooth
private local instance staticSurfaceLimitT2 : T2Space L.M := L.t2

theorem staticScalarNormalized_limit_scalar_one
    (g : SmoothRiemannianMetric I M) (x : ℕ → M)
    (hQ : ∀ i, 0 < metricScalarAt (I := I) g (x i))
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
      (Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x (fun i => Real.sqrt (metricScalarAt (I := I) g (x i)))
        (fun i => Real.sqrt_pos.mpr (hQ i))) L subseq)
    (C : Convergence.MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k) :
    metricScalarAt (I := I) L.metric L.basepoint = 1 := by
  apply Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains C hcanonical
  intro k
  change metricScalarAt (I := I)
    (scaleMetric (Real.sqrt (metricScalarAt (I := I) g (x (subseq k))) ^ 2)
      (sq_pos_of_pos (Real.sqrt_pos.mpr (hQ (subseq k)))) g) (x (subseq k)) = 1
  rw [metricScalarAt_scaleMetric, Real.sq_sqrt (hQ (subseq k)).le]
  exact inv_mul_cancel₀ (hQ (subseq k)).ne'

end ScalarNormalization

theorem false_of_static_surface_scalar_normalized_compactness
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hdim : Module.finrank ℝ E = 2)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (hQ : ∀ i, 0 < metricScalarAt (I := I) g (x i))
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I) g p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (metricScalarAt (I := I) g (x i)) *
      (riemannianEDistOf (I := I) g p (x i)).toReal) atTop atTop)
    (P : Convergence.MetricCompactLimit (I := I)
      (Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x (fun i => Real.sqrt (metricScalarAt (I := I) g (x i)))
        (fun i => Real.sqrt_pos.mpr (hQ i))))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : @ConnectedSpace P.limit.M P.limit.topology) : False := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let L := P.limit
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : ConnectedSpace L.M := hconnected
  have hD : P.convergence.metrics.domain =
      CanonicalMetricCompactness.canonicalSourceData P.maps := funext hcanonical
  have hconv : ∀ K : Set L.M, IsCompact K →
      Convergence.metricSourceConvergesOn (I := I) P.maps
        (CanonicalMetricCompactness.canonicalSourceData P.maps) K 2 := by
    intro K hK
    have h := P.convergence.metrics.converges K hK 2
    rw [hD] at h
    exact h
  have hRic : ∀ y : L.M, ∀ v : TangentSpace I y,
      0 ≤ ricciTensor (I := I) L.metric y v v := by
    apply ricci_nonnegative_of_pointed_canonical_convergence hconv
    apply Filter.Eventually.of_forall
    intro k y _hy
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) _ (P.maps.map k y)).mpr
    intro v w
    change metricRm04StandardAt (I := I)
      (scaleMetric (Real.sqrt (metricScalarAt (I := I) g (x (P.subseq k))) ^ 2)
        (sq_pos_of_pos (Real.sqrt_pos.mpr (hQ (P.subseq k)))) g)
      (P.maps.map k y) v w w v ≥ 0
    rw [DifferentialGeometry.Geometry.Curvature.metricRmStandard_scale]
    exact mul_nonneg (sq_nonneg _)
      (((metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
        (I := I) g (P.maps.map k y)).mp (hsec (P.maps.map k y))) v w)
  have hscalar : metricScalarAt (I := I) L.metric L.basepoint = 1 :=
    staticScalarNormalized_limit_scalar_one g x hQ P.maps P.convergence.metrics hcanonical
  have hreference : ∀ k, (P.convergence.metrics.domain k).referenceMetric =
      (P.convergence.metrics.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  obtain ⟨gamma, _hgamma, _hbase, hline⟩ :=
    exists_riemannian_line_of_rescaled_pointed_convergence g hg hsec p x
      (fun i => Real.sqrt (metricScalarAt (I := I) g (x i)))
      (fun i => Real.sqrt_pos.mpr (hQ i)) hescape hscaled P.strictMono
      P.maps P.convergence.metrics hreference P.limit_complete hconnected
  have hcompleteLimit : RiemannianMetricComplete (I := I) L.metric :=
    ⟨MetricComplete.complete L P.limit_complete⟩
  have hpos : 0 < metricScalarAt (I := I) L.metric L.basepoint := by
    rw [hscalar]
    exact zero_lt_one
  exact not_intrinsic_line_of_surface_scalar_pos L.metric hcompleteLimit hdim hRic
    L.basepoint hpos ⟨gamma, hline⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section StaticSurfaceLocalCompactness

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance staticCompactnessMeasurable : MeasurableSpace M := borel M
private local instance staticCompactnessBorel : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)
  (hjets : ∀ A : ℝ, 0 < A → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (q : M) (r : ℝ) (hQ : 0 < metricScalarAt (I := I) g q),
      (∀ z, (riemannianEDistOf (I := I) g z q).toReal < r →
        metricScalarAt (I := I) g z ≤ 4 * metricScalarAt (I := I) g q) →
      A + 1 / 2 < r * Real.sqrt (metricScalarAt (I := I) g q) →
      ∀ y : M,
        riemannianEDistOf (I := I) (scaleMetric (metricScalarAt (I := I) g q) hQ g)
          q y ≤ ENNReal.ofReal A →
        CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (scaleMetric (metricScalarAt (I := I) g q) hQ g) y ≤ C)

include hjets

theorem exists_staticScalarNormalized_metric_compactness
    (hg : RiemannianMetricComplete (I := I) g)
    (x : ℕ → M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < metricScalarAt (I := I) g (x i))
    (hlocal : ∀ i z, (riemannianEDistOf (I := I) g z (x i)).toReal < r i →
      metricScalarAt (I := I) g z ≤ 4 * metricScalarAt (I := I) g (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (metricScalarAt (I := I) g (x i)))
      atTop atTop)
    (hinj : Bounds.BaseInjBound (I := I)
      (Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
        (fun i => Real.sqrt (metricScalarAt (I := I) g (x i)))
        (fun i => Real.sqrt_pos.mpr (hQ i)))) :
    ∃ P : Convergence.MetricCompactLimit (I := I)
      (Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x
        (fun i => Real.sqrt (metricScalarAt (I := I) g (x i)))
        (fun i => Real.sqrt_pos.mpr (hQ i))),
      (∀ k, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData P.maps k) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  let lam := fun i => Real.sqrt (metricScalarAt (I := I) g (x i))
  let hlam : ∀ i, 0 < lam i := fun i => Real.sqrt_pos.mpr (hQ i)
  let X := Geometry.Comparison.Toponogov.spatialRescaledPointedSeq g x lam hlam
  have hcomplete : SeqMetricComplete (I := I) X :=
    Geometry.Comparison.Toponogov.spatialRescaledPointedSeq_complete g hg x lam hlam
  have hlocalJets : ∀ A : ℝ, 0 < A → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop, ∀ y : M,
        riemannianEDistOf (I := I) (X.obj i).metric (x i) y ≤ ENNReal.ofReal A →
        CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (X.obj i).metric y ≤ C := by
    intro A hA m
    obtain ⟨C, hC, hbound⟩ := hjets A hA m
    refine ⟨C, hC, ?_⟩
    filter_upwards [hexpand.eventually_gt_atTop (A + 1 / 2)] with i hi
    intro y hy
    have hmetric : (X.obj i).metric = scaleMetric (metricScalarAt (I := I) g (x i))
        (hQ i) g := by
      change scaleMetric (Real.sqrt (metricScalarAt (I := I) g (x i)) ^ 2)
        (sq_pos_of_pos (Real.sqrt_pos.mpr (hQ i))) g = _
      congr 1
      exact Real.sq_sqrt (hQ i).le
    rw [hmetric] at hy ⊢
    exact hbound (x i) (r i) (hQ i) (hlocal i) hi y hy
  obtain ⟨P, hcanonical, _hreference, hconnected⟩ :=
    exists_local_pointed_metric_compactness X hcomplete
      (fun _ => inferInstance) hinj hlocalJets
  exact ⟨P, hcanonical, hconnected⟩

theorem static_surface_scalar_bddAbove_of_local_normalized_jets
    (hg : RiemannianMetricComplete (I := I) g) (hdim : Module.finrank ℝ E = 2)
    (hnonneg : ∀ z, 0 ≤ metricScalarAt (I := I) g z)
    (hsec : ∀ z, metricRm04At (I := I) g z ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (kappa : ℝ) (hkappa : 0 < kappa)
    (hnc : ∀ (p : M) (rho : ℝ), 0 < rho →
      (∀ z ∈ riemannianBallOf (I := I) g p rho,
        rho ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g z 4
          (metricRm04At (I := I) g z) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf (I := I) g p rho)) :
    BddAbove (Set.range (metricScalarAt (I := I) g)) := by
  classical
  by_contra hunbounded
  let p : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨x, r, hQ, _hr, _hQescape, hexpand, hdist, hscaled, hlocal, ⟨hinj⟩, _hbase⟩ :=
    exists_static_surface_blowup_with_baseInjBound g hg hdim hnonneg hsec
      kappa hkappa hnc hunbounded p
  obtain ⟨P, hcanonical, hconnected⟩ := exists_staticScalarNormalized_metric_compactness
    g hjets hg x r hQ hlocal hexpand hinj
  exact false_of_static_surface_scalar_normalized_compactness g hg hdim hsec
    p x hQ hdist hscaled P hcanonical hconnected

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end StaticSurfaceLocalCompactness
