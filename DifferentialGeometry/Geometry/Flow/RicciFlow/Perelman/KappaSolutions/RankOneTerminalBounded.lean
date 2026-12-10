module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StaticSurfaceLineContradiction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StaticSurfaceSelectedInjectivity
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Product
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimSpatialJets
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossBall
public import DifferentialGeometry.Geometry.Metric.UniversalCover.CurvatureDerivatives
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNonnegative

@[expose] public section

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct

open DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

section Transport

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

private theorem riemannianEDistOf_proj_le [LocallyPathConnectedSpace M₁]
    [SemilocallySimplyConnectedSpace M₁] [Inhabited M₁]
    (g : SmoothRiemannianMetric I₁ M₁) (x' y' : UniversalCover M₁) :
    riemannianEDistOf (I := I₁) g (UniversalCover.proj x') (UniversalCover.proj y') ≤
      riemannianEDistOf (I := I₁) (UniversalCover.liftedMetric (I := I₁) g) x' y' := by
  refine DifferentialGeometry.Geometry.Metric.riemannianEDistOf_le_of_pullback_inner (UniversalCover.liftedMetric (I := I₁) g) g
    UniversalCover.proj UniversalCover.proj_contMDiff ?_ x' y'
  intro z v w
  rw [(UniversalCover.proj_hasMFDerivAt_id (I := I₁) (M := M₁) z).mfderiv]
  rfl

private theorem riemannianEDistOf_prodMk_le
    (h : SmoothRiemannianMetric I₁ M₁)
    (gP : SmoothRiemannianMetric (I₁.prod 𝓘(ℝ, ℝ)) (M₁ × ℝ)) (b : ℝ)
    (hproduct : ∀ (z : M₁) (s : ℝ) (v w : TangentSpace I₁ z) (a c : ℝ),
      gP.inner (z, s) (v, a) (w, c) = h.inner z v w + b * (a * c))
    (s : ℝ) (z y : M₁) :
    riemannianEDistOf (I := I₁.prod 𝓘(ℝ, ℝ)) gP (z, s) (y, s) ≤
      riemannianEDistOf (I := I₁) h z y := by
  refine DifferentialGeometry.Geometry.Metric.riemannianEDistOf_le_of_pullback_inner h gP (fun p : M₁ => (p, s))
    (contMDiff_id.prodMk contMDiff_const) ?_ z y
  intro p v w
  have hd : ∀ t : TangentSpace I₁ p,
      mfderiv I₁ (I₁.prod 𝓘(ℝ, ℝ)) (fun r : M₁ => (r, s)) p t = (t, (0 : ℝ)) := by
    intro t
    rw [mfderiv_prod_left]
    rfl
  rw [hd v, hd w]
  exact (hproduct p s v w 0 0).trans (by ring)

private theorem liftedMetric_scaleMetric_inner [LocallyPathConnectedSpace M₁]
    [SemilocallySimplyConnectedSpace M₁] [Inhabited M₁]
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I₁ M₁)
    (x' : UniversalCover M₁) (v w : TangentSpace I₁ x') :
    (UniversalCover.liftedMetric (I := I₁) (scaleMetric c hc g)).inner x' v w =
      c * (UniversalCover.liftedMetric (I := I₁) g).inner x' v w :=
  rfl

end Transport

section Flow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D}

local instance terminalJetsTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance terminalJetsCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance terminalJetsSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance terminalJetsC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance terminalJetsT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance terminalJetsSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance terminalJetsTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
local instance terminalJetsInhabited {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : Inhabited F.M := ⟨F.basepoint⟩
local instance terminalJetsLocallyPathConnected {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance terminalJetsSemilocallySimplyConnected {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)

omit [I.Boundaryless] in
private theorem klim_rescaled_terminal_jet_bound {kappa : ℝ} (hK : KLim (I := I) kappa F)
    {K : ℝ → ℝ}
    (hKbound : ∀ (D' : Analysis.TimeInterval.RealTimeInterval) (G : PointedFlowData.{u, uE, uH} (I := I) D'),
      KLim kappa G → G.S.scalar 0 G.basepoint = 1 →
      ∀ A : ℝ, 0 ≤ A → ∀ s : ℝ, s ≤ 0 → ∀ m : ℕ, ∀ z : G.M,
        riemannianEDistOf (I := I) (G.S.metric 0) G.basepoint z ≤ ENNReal.ofReal A →
        CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (G.S.metric s) z ≤
          shiLocalUniformBound 3 m (K A) (Real.sqrt (K A)) * K A)
    (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (x : F.M) (c : ℝ) (hc : 0 < c)
    (hvalue : F.S.scalar 0 x = c) (z : F.M)
    (hz : riemannianEDistOf (I := I) (scaleMetric c hc (F.S.metric 0)) x z ≤
      ENNReal.ofReal A) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (scaleMetric c hc (F.S.metric 0)) z ≤
      shiLocalUniformBound 3 m (K A) (Real.sqrt (K A)) * K A := by
  have h0 : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  have hGmetric :
      (curvatureNormalizedFlow F hK.carrier_eq hK.regular_eq 0 c hc h0 x).S.metric 0 =
        scaleMetric c hc (F.S.metric 0) := by
    change scaleMetric c hc (F.S.metric (parabolicTime 0 c 0)) = _
    rw [parabolicTime_zero]
  have hKG : KLim kappa (curvatureNormalizedFlow F hK.carrier_eq hK.regular_eq 0 c hc h0 x) :=
    KLim.curvatureNormalizedFlow F hK 0 c hc h0 x hvalue
  have hbase :
      (curvatureNormalizedFlow F hK.carrier_eq hK.regular_eq 0 c hc h0 x).S.scalar 0
        (curvatureNormalizedFlow F hK.carrier_eq hK.regular_eq 0 c hc h0 x).basepoint = 1 :=
    curvatureNormalizedFlow_scalar_base F hK.carrier_eq hK.regular_eq 0 c hc h0 x hvalue
  have hres := hKbound DifferentialGeometry.Geometry.Neck.ancientTimeInterval
    (curvatureNormalizedFlow F hK.carrier_eq hK.regular_eq 0 c hc h0 x) hKG hbase A hA 0 le_rfl
    m z (by rw [hGmetric]; exact hz)
  rwa [hGmetric] at hres

private theorem terminal_surface_factor_jet_le {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (P : TerminalSurfaceProduct (I := I) (F.S.metric 0)) {K : ℝ → ℝ}
    (hKbound : ∀ (D' : Analysis.TimeInterval.RealTimeInterval) (G : PointedFlowData.{u, uE, uH} (I := I) D'),
      KLim kappa G → G.S.scalar 0 G.basepoint = 1 →
      ∀ A : ℝ, 0 ≤ A → ∀ s : ℝ, s ≤ 0 → ∀ m : ℕ, ∀ z : G.M,
        riemannianEDistOf (I := I) (G.S.metric 0) G.basepoint z ≤ ENNReal.ofReal A →
        CurvatureOperator.Derivatives.curvDerivNorm (I := I) m (G.S.metric s) z ≤
          shiLocalUniformBound 3 m (K A) (Real.sqrt (K A)) * K A)
    (A : ℝ) (hA : 0 ≤ A) (m : ℕ) (q : P.S)
    (hQ : 0 < metricScalarAt (I := 𝓡 2) P.h q) (y : P.S)
    (hy : riemannianEDistOf (I := 𝓡 2)
      (scaleMetric (metricScalarAt (I := 𝓡 2) P.h q) hQ P.h) q y ≤ ENNReal.ofReal A) :
    CurvatureOperator.Derivatives.curvDerivNorm (I := 𝓡 2) m
        (scaleMetric (metricScalarAt (I := 𝓡 2) P.h q) hQ P.h) y ≤
      shiLocalUniformBound 3 m (K A) (Real.sqrt (K A)) * K A := by
  classical
  let _ : ConnectedSpace F.M := hK.connected
  let c : ℝ := metricScalarAt (I := 𝓡 2) P.h q
  let g : SmoothRiemannianMetric I F.M := scaleMetric c hQ (F.S.metric 0)
  let h : SmoothRiemannianMetric (𝓡 2) P.S := scaleMetric c hQ P.h
  let gU : SmoothRiemannianMetric I (UniversalCover F.M) :=
    UniversalCover.liftedMetric (I := I) g
  let gP : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P.S × ℝ) :=
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gU P.Phi
  have hx : metricScalarAt (I := I) (F.S.metric 0)
      (UniversalCover.proj (P.Phi (q, 0))) = c :=
    Geometry.Metric.universalCover_product_scalar_eq (F.S.metric 0) P.h P.Phi P.product q 0
  have hgP : ∀ (z : P.S) (s : ℝ) (v w : TangentSpace (𝓡 2) z) (a b : ℝ),
      gP.inner (z, s) (v, a) (w, b) = h.inner z v w + c * (a * b) := by
    intro z s v w a b
    have hA := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner gU P.Phi (z, s) (v, a) (w, b)
    have hB := liftedMetric_scaleMetric_inner (I₁ := I) c hQ (F.S.metric 0)
      (P.Phi (z, s))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I P.Phi (z, s) (v, a))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I P.Phi (z, s) (w, b))
    have hD : c * (P.h.inner z v w + a * b) = h.inner z v w + c * (a * b) := by
      change c * (P.h.inner z v w + a * b) =
        (scaleMetric c hQ P.h).inner z v w + c * (a * b)
      rw [scaleMetric_inner, mul_add]
    exact hA.trans (hB.trans
      ((congrArg (fun t : ℝ => c * t) (P.product z s v w a b)).trans hD))
  have hdist : riemannianEDistOf (I := I) g
      (UniversalCover.proj (P.Phi (q, 0)))
      (UniversalCover.proj (P.Phi (y, 0))) ≤ ENNReal.ofReal A := by
    calc
      _ ≤ riemannianEDistOf (I := I) gU (P.Phi (q, 0)) (P.Phi (y, 0)) :=
        riemannianEDistOf_proj_le g (P.Phi (q, 0)) (P.Phi (y, 0))
      _ = riemannianEDistOf (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) gP (q, 0) (y, 0) :=
        (DifferentialGeometry.Geometry.Metric.riemannianEDistOf_pullbackMetricCross gU P.Phi (q, 0) (y, 0)).symm
      _ ≤ riemannianEDistOf (I := 𝓡 2) h q y :=
        riemannianEDistOf_prodMk_le h gP c hgP 0 q y
      _ ≤ ENNReal.ofReal A := hy
  calc
    CurvatureOperator.Derivatives.curvDerivNorm (I := 𝓡 2) m h y ≤
        CurvatureOperator.Derivatives.curvDerivNorm (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) m gP (y, 0) :=
      curvDerivNorm_le_product_real_of_inner_eq h gP c hQ hgP m y 0
    _ = CurvatureOperator.Derivatives.curvDerivNorm (I := I) m gU (P.Phi (y, 0)) :=
      curvatureDerivativeNorm_pullbackMetricCross gU P.Phi m (y, 0)
    _ = CurvatureOperator.Derivatives.curvDerivNorm (I := I) m g
        (UniversalCover.proj (P.Phi (y, 0))) :=
      Geometry.Metric.curvDerivNorm_liftedMetric g m (P.Phi (y, 0))
    _ ≤ shiLocalUniformBound 3 m (K A) (Real.sqrt (K A)) * K A :=
      klim_rescaled_terminal_jet_bound hK hKbound A hA m
        (UniversalCover.proj (P.Phi (q, 0))) c hQ hx _ hdist

theorem terminal_surface_factor_local_jets {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (hdim : Module.finrank ℝ E = 3) (P : TerminalSurfaceProduct (I := I) (F.S.metric 0)) :
    ∀ A : ℝ, 0 < A → ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : P.S) (r : ℝ) (hQ : 0 < metricScalarAt (I := 𝓡 2) P.h q),
        (∀ z, (riemannianEDistOf (I := 𝓡 2) P.h z q).toReal < r →
          metricScalarAt (I := 𝓡 2) P.h z ≤ 4 * metricScalarAt (I := 𝓡 2) P.h q) →
        A + 1 / 2 < r * Real.sqrt (metricScalarAt (I := 𝓡 2) P.h q) →
        ∀ y : P.S,
          riemannianEDistOf (I := 𝓡 2)
              (scaleMetric (metricScalarAt (I := 𝓡 2) P.h q) hQ P.h) q y ≤
            ENNReal.ofReal A →
          CurvatureOperator.Derivatives.curvDerivNorm (I := 𝓡 2) m
            (scaleMetric (metricScalarAt (I := 𝓡 2) P.h q) hQ P.h) y ≤ C := by
  classical
  obtain ⟨K, _hKpos, hKbound⟩ :=
    exists_normalized_klim_spatial_jet_constants (I := I) hdim kappa
  intro A hA m
  refine ⟨max 0 (shiLocalUniformBound 3 m (K A) (Real.sqrt (K A)) * K A), le_max_left _ _, ?_⟩
  intro q _r hQ _hlocal _hexpand y hy
  exact le_trans
    (terminal_surface_factor_jet_le hK P hKbound A hA.le m q hQ y hy) (le_max_right _ _)

end Flow

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
end

open DifferentialGeometry.Geometry.Curvature.DimensionThree.TerminalSurfaceProduct

open DifferentialGeometry.Geometry.Curvature.DimensionThree

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem metricScalarAt_nonneg_of_sectional_nonneg
    (g : SmoothRiemannianMetric I M)
    (hsec : ∀ (x : M) (v w : TangentSpace I x), 0 ≤ metricRm04StandardAt (I := I) g x v w w v)
    (x : M) : 0 ≤ metricScalarAt (I := I) g x :=
  DifferentialGeometry.Geometry.Curvature.metricScalarAt_nonnegative_of_sectional_nonnegative
    (I := I) g hsec x

end Scalar

section Flow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} {F : PointedFlowData.{u, uE, uH} (I := I) D}

local instance rankOneTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance rankOneCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance rankOneSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance rankOneC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance rankOneT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance rankOneSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance rankOneTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
local instance rankOneInhabited {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : Inhabited F.M := ⟨F.basepoint⟩
local instance rankOneLocallyPathConnected {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : LocallyPathConnectedSpace F.M := by
  let _ : LocallyPathConnectedSpace H :=
    I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H F.M
local instance rankOneSemilocallySimplyConnected {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SemilocallySimplyConnectedSpace F.M :=
  manifold_semilocallySimplyConnectedSpace (I := I) (M := F.M)
private local instance rankOneMeasurable {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : MeasurableSpace F.M := borel F.M
private local instance rankOneBorel {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : BorelSpace F.M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem klim_terminal_tensor_noncollapsed {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (p : F.M) (rho : ℝ) (hrho : 0 < rho)
    (hRm : ∀ z ∈ riemannianBallOf (I := I) (F.S.metric 0) p rho,
      rho ^ 4 * normSq0S (I := I) (F.S.metric 0) z 4
        (metricRm04At (I := I) (F.S.metric 0) z) ≤ 1) :
    ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
        (riemannianBallOf (I := I) (F.S.metric 0) p rho) := by
  have h0 : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  let B : Noncollapsing.FlowMetricBall (I := I) (M := F.M) F.S ⟨0, h0⟩ := ⟨p, rho, hrho⟩
  have hB : B.IsSpatiallyRmControlled := by
    intro z hz
    simpa only [B, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using hRm z hz
  have hvolume := (hK.noncollapsed ⟨0, h0⟩ B hB).2
  change ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
      (riemannianBallOf (I := I) (F.S.metric 0) p rho) at hvolume
  exact hvolume

theorem KLim.rankOne_terminal_scalar_bddAbove {kappa : ℝ} (hK : KLim (I := I) kappa F)
    (hdim : Module.finrank ℝ E = 3) (P : TerminalSurfaceProduct (I := I) (F.S.metric 0)) :
    BddAbove (Set.range (F.S.scalar 0)) := by
  classical
  let _ : ConnectedSpace F.M := hK.connected
  have hdim2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by rw [hdim2]; norm_num⟩
  have hsecnn : ∀ (x : P.S) (v w : TangentSpace (𝓡 2) x),
      0 ≤ metricRm04StandardAt (I := 𝓡 2) P.h x v w w v :=
    (DifferentialGeometry.Geometry.hasNonnegativeSectionalCurvature_iff (I := 𝓡 2) P.h).mp
      P.positive.toNonnegative
  have hsec : ∀ z : P.S, metricRm04At (I := 𝓡 2) P.h z ∈
      tensor04SectionalNonnegativeCone (I := 𝓡 2) (M := P.S) := fun z =>
    (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (I := 𝓡 2) P.h z).mpr (hsecnn z)
  have hnonneg : ∀ z : P.S, 0 ≤ metricScalarAt (I := 𝓡 2) P.h z :=
    metricScalarAt_nonneg_of_sectional_nonneg (I := 𝓡 2) P.h hsecnn
  have hnc : ∀ (p : P.S) (rho : ℝ), 0 < rho →
      (∀ z ∈ riemannianBallOf (I := 𝓡 2) P.h p rho,
        rho ^ 4 * normSq0S (I := 𝓡 2) P.h z 4 (metricRm04At (I := 𝓡 2) P.h z) ≤ 1) →
      ENNReal.ofReal (kappa / 2) *
          ENNReal.ofReal rho ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤
        riemannianVolumeMeasure (I := 𝓡 2) (M := P.S) P.h
          (riemannianBallOf (I := 𝓡 2) P.h p rho) := by
    intro p rho hrho hRm
    rw [hdim2]
    exact Geometry.Comparison.Volume.noncollapsed_factor_of_product (F.S.metric 0) kappa
      P.h P.Phi P.product
      (klim_terminal_tensor_noncollapsed hK) p rho hrho hRm
  have hbdd : BddAbove (Set.range (metricScalarAt (I := 𝓡 2) P.h)) :=
    static_surface_scalar_bddAbove_of_local_normalized_jets (I := 𝓡 2) P.h
      (terminal_surface_factor_local_jets hK hdim P) P.complete hdim2 hnonneg hsec
      (kappa / 2) (by linarith [hK.kappa_pos]) hnc
  have hdown : BddAbove (Set.range (metricScalarAt (I := I) (F.S.metric 0))) :=
    (Geometry.Metric.bddAbove_scalar_iff_of_universalCover_product (F.S.metric 0) P.h P.Phi
      P.product).mpr hbdd
  exact hdown

end Flow

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
