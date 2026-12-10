module

public import DifferentialGeometry.Geometry.Curvature.CrossModelCurvatureTransport
public import DifferentialGeometry.Geometry.Curvature.ProductCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceScalarPositive
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Metric
public import DifferentialGeometry.Topology.Covering.Basic
public import DifferentialGeometry.Topology.Covering.SemilocallySimplyConnected
public import DifferentialGeometry.Geometry.Comparison.Volume.ProductNoncollapse
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
  (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance splitSurfaceGeometryBaseTopology : TopologicalSpace F.M := F.topology
local instance splitSurfaceGeometryBaseCharted : ChartedSpace H F.M := F.charted
local instance splitSurfaceGeometryBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance splitSurfaceGeometryBaseC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance splitSurfaceGeometryBaseT2 : T2Space F.M := F.t2
local instance splitSurfaceGeometryBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance splitSurfaceGeometryBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance splitSurfaceGeometryBaseLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance splitSurfaceGeometryBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

local instance splitSurfaceGeometrySurfaceTopology : TopologicalSpace G.M := G.topology
local instance splitSurfaceGeometrySurfaceCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
local instance splitSurfaceGeometrySurfaceSmooth : IsManifold (𝓡 2) ∞ G.M := G.smooth
local instance splitSurfaceGeometrySurfaceC1 : IsManifold (𝓡 2) 1 G.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance splitSurfaceGeometrySurfaceT2 : T2Space G.M := G.t2
local instance splitSurfaceGeometrySurfaceSigma : SigmaCompactSpace G.M := G.sigmaCompact

variable (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
  (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (y : G.M) (s : ℝ)
    (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
    (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
      (G.S.metric t).inner y v w + a * c)

include hproduct

theorem splitSurface_nonnegativeCurvatureOperator {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (t : ℝ) (ht : t ≤ 0) :
    PointedFlowNonnegativeCurvatureOperator (I := 𝓡 2) G t := by
  intro y
  let gP := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
    (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi
  have hP (q : G.M) (s : ℝ) (a b : TangentSpace (𝓡 2) q) (c d : ℝ) :
      gP.inner (q, s) (a, c) (b, d) = (G.S.metric t).inner q a b + c * d := by
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi
      (q, s) (a, c) (b, d)).trans (hproduct t ht q s a b c d)
  have hbase : metricAlgebraicCurvatureTensorAt (I := I) (F.S.metric t)
      (UniversalCover.proj (Phi (y, 0))) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) := by
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric t) (UniversalCover.proj (Phi (y, 0)))).mpr
    intro m d a b
    simpa only [metricRm04StandardAt_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      hF.nonnegativeCurvatureOperator t ht
        (UniversalCover.proj (Phi (y, 0))) m d a b
  have hlift : metricAlgebraicCurvatureTensorAt (I := I)
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) (Phi (y, 0)) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) :=
    (DifferentialGeometry.Topology.Covering.UniversalCover.metricAlgebraicCurvatureTensorAt_lifted_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.metric t) (Phi (y, 0))).mpr hbase
  have hcross : metricAlgebraicCurvatureTensorAt
      (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP (y, (0 : ℝ)) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) :=
    metricCurvatureOperatorNonnegative_pullbackCross
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi (y, 0) hlift
  have hsurface : metricAlgebraicCurvatureTensorAt (I := 𝓡 2)
      (G.S.metric t) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := 𝓡 2) :=
    (metricAlgebraicCurvatureTensorAt_prod_real_mem_operatorCone_iff
      (G.S.metric t) gP hP y 0).mp hcross
  intro n c v w
  have htest :=
    (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := 𝓡 2) (G.S.metric t) y).mp hsurface n c v w
  simpa only [metricRm04StandardAt_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using htest

theorem splitSurface_rmNormSq_eq
    (t : ℝ) (ht : t ≤ 0) (y : G.M) :
    G.rmNormSq (I := 𝓡 2) t y =
      F.rmNormSq (I := I) t (UniversalCover.proj (Phi (y, 0))) := by
  let gP := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
    (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi
  have hP (q : G.M) (s : ℝ) (a b : TangentSpace (𝓡 2) q) (c d : ℝ) :
      gP.inner (q, s) (a, c) (b, d) = (G.S.metric t).inner q a b + c * d := by
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
      (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi
      (q, s) (a, c) (b, d)).trans (hproduct t ht q s a b c d)
  have hp := metricRmNormSq_prod_real (G.S.metric t) gP hP y 0
  have hc := DifferentialGeometry.Geometry.Curvature.metricRmNormSq_pullbackCross
    (UniversalCover.liftedMetric (I := I) (F.S.metric t)) Phi (y, 0)
  have hl := UniversalCover.normSq0S_metricRm04At_liftedMetric
    (F.S.metric t) (Phi (y, 0))
  change normSq0S (I := 𝓡 2) (G.S.metric t) y 4
      (metricRm04At (I := 𝓡 2) (G.S.metric t) y) =
    normSq0S (I := I) (F.S.metric t) (UniversalCover.proj (Phi (y, 0))) 4
      (metricRm04At (I := I) (F.S.metric t) (UniversalCover.proj (Phi (y, 0))))
  exact hp.symm.trans (hc.trans hl)

theorem splitSurface_scalarBounded_of_baseBound {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (C : ℝ) (hC : PointedFlowScalarBounded (I := I) F C)
    (hpositive : ∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) :
    PointedFlowScalarBounded (I := 𝓡 2) G (Real.sqrt 3 * C) := by
  intro t ht y
  have htzero : t ≤ 0 := by simpa using ht
  refine ⟨(hpositive t htzero y).le, ?_⟩
  have hnorm := ancientKappa_rmNormLeScalar F hdim hF t ht
    (UniversalCover.proj (Phi (y, 0)))
  have hscalar : G.S.scalar t y =
      Real.sqrt (F.rmNormSq (I := I) t (UniversalCover.proj (Phi (y, 0)))) := by
    rw [← splitSurface_rmNormSq_eq F G Phi hproduct t htzero y,
      pointedSurface_rmNormSq_eq_scalar_sq G (by simp),
      Real.sqrt_sq (hpositive t htzero y).le]
  rw [hscalar]
  exact hnorm.trans (mul_le_mul_of_nonneg_left
    (hC t ht (UniversalCover.proj (Phi (y, 0)))).2 (Real.sqrt_nonneg 3))

theorem splitSurface_ancient_geometry {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hpositive : ∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, t ≤ 0 → PointedFlowNonnegativeCurvatureOperator (I := 𝓡 2) G t) ∧
      PointedFlowScalarBounded (I := 𝓡 2) G C ∧
      PointedFlowRmNormSqBounded (I := 𝓡 2) G (C ^ 2) ∧
      PointedFlowNotFlat (I := 𝓡 2) G := by
  obtain ⟨C, hC, hRm⟩ := ancientKappa_rmNormSqBounded F hdim hF
  have hCnonneg : 0 ≤ C :=
    (hC 0 (by simp) F.basepoint).1.trans (hC 0 (by simp) F.basepoint).2
  refine ⟨Real.sqrt 3 * C, mul_nonneg (Real.sqrt_nonneg 3) hCnonneg, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact splitSurface_nonnegativeCurvatureOperator F G Phi hproduct hF t ht
  · exact splitSurface_scalarBounded_of_baseBound F G Phi hproduct hF hdim C hC hpositive
  · intro t ht y
    rw [splitSurface_rmNormSq_eq F G Phi hproduct t (by simpa using ht) y]
    exact hRm t ht (UniversalCover.proj (Phi (y, 0)))
  · exact pointedFlowNotFlat_of_scalar_ne_zero (I := 𝓡 2) G (by simp) G.basepoint
      (ne_of_gt (hpositive 0 le_rfl G.basepoint))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
  (G : PointedFlowData.{u, 0, 0} (I := 𝓡 2) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance splitSurfaceKappaBaseTopology : TopologicalSpace F.M := F.topology
local instance splitSurfaceKappaBaseCharted : ChartedSpace H F.M := F.charted
local instance splitSurfaceKappaBaseSmooth : IsManifold I ∞ F.M := F.smooth
local instance splitSurfaceKappaBaseC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance splitSurfaceKappaBaseT2 : T2Space F.M := F.t2
local instance splitSurfaceKappaBaseSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance splitSurfaceKappaBaseInhabited : Inhabited F.M := ⟨F.basepoint⟩
local instance splitSurfaceKappaBaseLocallyPathConnected : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance splitSurfaceKappaBaseSemilocallySimplyConnected :
    SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)
local instance splitSurfaceKappaBaseMeasurable : MeasurableSpace F.M := borel F.M
local instance splitSurfaceKappaBaseBorel : BorelSpace F.M := ⟨rfl⟩

local instance splitSurfaceKappaSurfaceTopology : TopologicalSpace G.M := G.topology
local instance splitSurfaceKappaSurfaceCharted :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) G.M := G.charted
local instance splitSurfaceKappaSurfaceSmooth : IsManifold (𝓡 2) ∞ G.M := G.smooth
local instance splitSurfaceKappaSurfaceC1 : IsManifold (𝓡 2) 1 G.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance splitSurfaceKappaSurfaceT2 : T2Space G.M := G.t2
local instance splitSurfaceKappaSurfaceSigma : SigmaCompactSpace G.M := G.sigmaCompact
local instance splitSurfaceKappaSurfaceMeasurable : MeasurableSpace G.M := borel G.M
local instance splitSurfaceKappaSurfaceBorel : BorelSpace G.M := ⟨rfl⟩

variable (Phi : (G.M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover F.M)
  (hproduct : ∀ t : ℝ, t ≤ 0 → ∀ (y : G.M) (s : ℝ)
    (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
    (UniversalCover.liftedMetric (I := I) (F.S.metric t)).inner (Phi (y, s))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
      (G.S.metric t).inner y v w + a * c)

include hproduct

theorem splitSurface_noncollapsed_all_scales {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) :
    PointedFlowNoncollapsedAllScales (I := 𝓡 2) G (kappa / 2) := by
  let _ : ConnectedSpace F.M := hF.connected
  intro time B hRm
  refine ⟨div_pos hF.kappa_pos (by norm_num), ?_⟩
  have hbase : ∀ (p : F.M) (rho : ℝ), 0 < rho →
      (∀ z ∈ riemannianBallOf (I := I) (F.S.metric (time : ℝ)) p rho,
        rho ^ 4 * normSq0S (I := I) (F.S.metric (time : ℝ)) z 4
          (metricRm04At (I := I) (F.S.metric (time : ℝ)) z) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (time : ℝ))
          (riemannianBallOf (I := I) (F.S.metric (time : ℝ)) p rho) := by
    intro p rho hrho hcurvature
    let B0 : Noncollapsing.FlowMetricBall (I := I) (M := F.M) F.S time := ⟨p, rho, hrho⟩
    have hB0 : B0.IsSpatiallyRmControlled := by
      intro z hz
      simpa only [B0, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
        metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hcurvature z hz
    have hvolume := (hF.noncollapsed time B0 hB0).2
    change ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric (time : ℝ))
        (riemannianBallOf (I := I) (F.S.metric (time : ℝ)) p rho) at hvolume
    exact hvolume
  have hsurface :
      ∀ z ∈ riemannianBallOf (I := 𝓡 2) (G.S.metric (time : ℝ))
        B.center B.radius,
      B.radius ^ 4 * normSq0S (I := 𝓡 2) (G.S.metric (time : ℝ)) z 4
        (metricRm04At (I := 𝓡 2) (G.S.metric (time : ℝ)) z) ≤ 1 := by
    intro z hz
    simpa only [Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using hRm z hz
  have ht : (time : ℝ) ≤ 0 := by simpa using time.property
  have hvolume := Geometry.Comparison.Volume.noncollapsed_factor_of_product
    (F.S.metric (time : ℝ)) kappa (G.S.metric (time : ℝ))
    Phi (hproduct (time : ℝ) ht) hbase
    B.center B.radius B.radius_pos hsurface
  change ENNReal.ofReal (kappa / 2) * ENNReal.ofReal B.radius ^
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤
    riemannianVolumeMeasure (I := 𝓡 2) (M := G.M) (G.S.metric (time : ℝ))
      (riemannianBallOf (I := 𝓡 2) (G.S.metric (time : ℝ)) B.center B.radius)
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hvolume

theorem splitSurface_toIsAncientKappaSolution {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hconnectedG : ConnectedSpace G.M)
    (hcompleteG : ∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := 𝓡 2) (G.atTime t))
    (hpositiveG : ∀ t : ℝ, t ≤ 0 → ∀ y : G.M, 0 < G.S.scalar t y) :
    IsAncientKappaSolution (I := 𝓡 2) (kappa / 2) G := by
  obtain ⟨C, _, hsign, hscalar, _, hnotFlat⟩ :=
    splitSurface_ancient_geometry F G Phi hproduct hF hdim hpositiveG
  exact
    { kappa_pos := div_pos hF.kappa_pos (by norm_num)
      carrier_eq := rfl
      regular_eq := rfl
      connected := hconnectedG
      complete := fun t ht => hcompleteG t (by simpa using ht)
      nonnegativeCurvatureOperator := fun t ht => hsign t (by simpa using ht)
      globalScalarBound := ⟨C, hscalar⟩
      noncollapsed := splitSurface_noncollapsed_all_scales F G Phi hproduct hF
      notFlat := hnotFlat }

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
