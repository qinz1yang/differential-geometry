module

public import DifferentialGeometry.Geometry.Comparison.Volume.PullbackBallVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.UniversalCoverNoncollapse
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Curvature.CrossModelCurvatureTransport
public import DifferentialGeometry.Geometry.Metric.Product.ProductVolume
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossBall
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [LocallyPathConnectedSpace N] [SemilocallySimplyConnectedSpace N] [Inhabited N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance productNoncollapseMeasurableN : MeasurableSpace N := borel N
private local instance productNoncollapseBorelN : BorelSpace N := ⟨rfl⟩
private local instance productNoncollapseMeasurableM : MeasurableSpace M := borel M
private local instance productNoncollapseBorelM : BorelSpace M := ⟨rfl⟩

private local instance productNoncollapseC1Cover :
    IsManifold I 1 (UniversalCover N) := IsManifold.of_le (n := ∞) (by decide)

omit [I.Boundaryless] in
private theorem noncollapsed_pullbackMetricCross_geometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
    [T2Space X] [SigmaCompactSpace X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y]
    (g : SmoothRiemannianMetric I Y) (Phi : X ≃ₘ⟮J, I⟯ Y)
    (kappa : ℝ) (n : ℕ)
    (hnoncollapse : ∀ (p : Y) (r : ℝ), 0 < r →
      (∀ z ∈ riemannianBallOf (I := I) g p r,
        r ^ 4 * normSq0S (I := I) g z 4 (metricRm04At (I := I) g z) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ n ≤
        riemannianVolumeMeasure (I := I) (M := Y) g
          (riemannianBallOf (I := I) g p r))
    (x : X) (r : ℝ) (hr : 0 < r)
    (hcurvature : ∀ z ∈
      riemannianBallOf (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r,
      r ^ 4 * normSq0S (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) z 4
        (metricRm04At (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) z) ≤ 1) :
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ n ≤
      riemannianVolumeMeasure (I := J) (M := X)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
        (riemannianBallOf (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r) := by
  have hball : Phi '' riemannianBallOf (I := J)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r =
      riemannianBallOf (I := I) g (Phi x) r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      change riemannianEDistOf (I := I) g (Phi x) (Phi w) < ENNReal.ofReal r
      simpa only [riemannianBallOf, Set.mem_ofPred_eq, riemannianEDistOf_pullbackMetricCross]
        using hw
    · intro hz
      refine ⟨Phi.symm z, ?_, ?_⟩
      · change riemannianEDistOf (I := J)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x (Phi.symm z) < ENNReal.ofReal r
        simpa only [riemannianBallOf, Set.mem_ofPred_eq, riemannianEDistOf_pullbackMetricCross,
          Phi.apply_symm_apply] using hz
      · exact Phi.apply_symm_apply z
  have hvol : riemannianVolumeMeasure (I := J) (M := X)
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
      (riemannianBallOf (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r) =
      riemannianVolumeMeasure (I := I) (M := Y) g
        (riemannianBallOf (I := I) g (Phi x) r) := by
    rw [Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross]
    rw [Measure.map_apply]
    · have hpre : (Phi.symm : Y → X) ⁻¹' riemannianBallOf (I := J)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r =
          riemannianBallOf (I := I) g (Phi x) r := by
        rw [← hball]
        ext z
        constructor
        · intro hz
          exact ⟨Phi.symm z, hz, Phi.apply_symm_apply z⟩
        · rintro ⟨w, hw, rfl⟩
          simpa only [Set.mem_preimage, Phi.symm_apply_apply] using hw
      rw [hpre]
    · exact Phi.symm.contMDiff.continuous.measurable
    · exact (isOpen_lt
        (continuous_riemannianEDist (I := J)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x) continuous_const).measurableSet
  calc
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ n ≤
        riemannianVolumeMeasure (I := I) (M := Y) g
          (riemannianBallOf (I := I) g (Phi x) r) := by
      apply hnoncollapse (Phi x) r hr
      intro z hz
      rw [← hball] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa only [DifferentialGeometry.Geometry.Curvature.metricRmNormSq_pullbackCross]
        using hcurvature w hw
    _ = riemannianVolumeMeasure (I := J) (M := X)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
        (riemannianBallOf (I := J) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r) := hvol.symm

theorem noncollapsed_factor_of_product
    (g : SmoothRiemannianMetric I N) (kappa : ℝ)
    (h : SmoothRiemannianMetric (𝓡 2) M)
    (Phi : (M × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover N)
    (hprod : ∀ (y : M) (s : ℝ) (v w : TangentSpace (𝓡 2) y) (a c : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Phi (y, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Phi (y, s) (w, c)) =
        h.inner y v w + a * c)
    (hnoncollapse : ∀ (p : N) (rho : ℝ), 0 < rho →
      (∀ z ∈ riemannianBallOf (I := I) g p rho,
        rho ^ 4 * normSq0S (I := I) g z 4 (metricRm04At (I := I) g z) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := N) g
          (riemannianBallOf (I := I) g p rho))
    (y : M) (r : ℝ) (hr : 0 < r)
    (hcurvature : ∀ z ∈ riemannianBallOf (I := 𝓡 2) h y r,
      r ^ 4 * normSq0S (I := 𝓡 2) h z 4 (metricRm04At (I := 𝓡 2) h z) ≤ 1) :
    ENNReal.ofReal (kappa / 2) * ENNReal.ofReal r ^ 2 ≤
      riemannianVolumeMeasure (I := 𝓡 2) (M := M) h
        (riemannianBallOf (I := 𝓡 2) h y r) := by
  by_cases hkappa : 0 ≤ kappa
  · have hdim : Module.finrank ℝ E = 3 := by
      have h := (Diffeomorph.mfderivToContinuousLinearEquiv Phi (by decide) (y, 0)).toLinearEquiv.finrank_eq
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E at h
      norm_num at h
      exact h.symm
    let _ : SigmaCompactSpace (UniversalCover N) :=
      Phi.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
    let gU : SmoothRiemannianMetric I (UniversalCover N) :=
      UniversalCover.liftedMetric (I := I) g
    have hcover : ∀ (p : UniversalCover N) (rho : ℝ), 0 < rho →
        (∀ z ∈ riemannianBallOf (I := I) gU p rho,
          rho ^ 4 * normSq0S (I := I) gU z 4 (metricRm04At (I := I) gU z) ≤ 1) →
        ENNReal.ofReal kappa * ENNReal.ofReal rho ^ 3 ≤
          riemannianVolumeMeasure (I := I) (M := UniversalCover N) gU
            (riemannianBallOf (I := I) gU p rho) := by
      intro p rho hrho hRm
      simpa only [gU, hdim] using
        noncollapsed_universalCover (I := I) (M := N) g kappa hnoncollapse p rho hrho hRm
    let gP : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) (M × ℝ) :=
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gU Phi
    have hprodP : ∀ (p : M × ℝ)
        (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
        gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2 := by
      rintro ⟨z, s⟩ v w
      change (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gU Phi).inner (z, s) v w = _
      rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
      exact hprod z s v.1 w.1 v.2 w.2
    have hproductNC : ∀ (p : M × ℝ) (rho : ℝ), 0 < rho →
        (∀ z : M × ℝ,
          riemannianEDistOf (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP p z < ENNReal.ofReal rho →
          rho ^ 4 * normSq0S (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP z 4
            (metricRm04At (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP z) ≤ 1) →
        ENNReal.ofReal kappa * ENNReal.ofReal rho ^ 3 ≤
          riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (M := M × ℝ) gP
            {z : M × ℝ |
              riemannianEDistOf (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP p z < ENNReal.ofReal rho} := by
      intro p rho hrho hRm
      exact noncollapsed_pullbackMetricCross_geometry
        (I := I) (J := (𝓡 2).prod 𝓘(ℝ, ℝ)) (X := M × ℝ) (Y := UniversalCover N)
        gU Phi kappa 3 hcover p rho hrho hRm
    exact Metric.surfaceProduct_tensor_half_noncollapsed
      h gP hprodP kappa hkappa hproductNC y r hr hcurvature
  · have hzero : ENNReal.ofReal (kappa / 2) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [hzero, zero_mul]
    exact bot_le

end DifferentialGeometry.Geometry.Comparison.Volume

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance crossModelNoncollapseMeasurableM : MeasurableSpace M := borel M
private local instance crossModelNoncollapseBorelM : BorelSpace M := ⟨rfl⟩
private local instance crossModelNoncollapseMeasurableN : MeasurableSpace N := borel N
private local instance crossModelNoncollapseBorelN : BorelSpace N := ⟨rfl⟩
private local instance crossModelNoncollapseC1M : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem tensor_noncollapsed_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Phi : M ≃ₘ⟮I, J⟯ N)
    (kappa : ℝ) (n : ℕ)
    (hnoncollapse : ∀ (p : N) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := J) g p r,
        r ^ 4 * normSq0S (I := J) g y 4 (metricRm04At (I := J) g y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ n ≤
        riemannianVolumeMeasure (I := J) (M := N) g
          (riemannianBallOf (I := J) g p r))
    (x : M) (r : ℝ) (hr : 0 < r)
    (hcurvature : ∀ y ∈
      riemannianBallOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r,
      r ^ 4 * normSq0S (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) y 4
        (metricRm04At (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) y) ≤ 1) :
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ n ≤
      riemannianVolumeMeasure (I := I) (M := M)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi)
        (riemannianBallOf (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi) x r) := by
  rw [DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross]
  apply hnoncollapse (Phi x) r hr
  intro y hy
  rw [← DifferentialGeometry.Geometry.Metric.image_riemannianBallOf_pullbackMetricCross g Phi x r] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simpa only [DifferentialGeometry.Geometry.Curvature.metricRmNormSq_pullbackCross] using hcurvature z hz

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

end
