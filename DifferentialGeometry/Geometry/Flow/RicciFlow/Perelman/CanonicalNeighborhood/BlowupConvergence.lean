module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SourceBallCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ComparisonOnWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.PointedPinchingLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedNoncollapse
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


def _root_.DifferentialGeometry.CheegerGromovCompactness.modelNoncollapseFactor : ℝ := 250 * 30 ^ 3

theorem _root_.DifferentialGeometry.CheegerGromovCompactness.modelNoncollapseFactor_pos : 0 < modelNoncollapseFactor := by
  unfold modelNoncollapseFactor
  norm_num

structure NormalizedSequence (eps kappa sigma : ℝ) (Phi : ℝ → ℝ)
    extends FlowSequence.{u} where
  depth : ℕ → ℝ
  scale : ℕ → ℝ
  depth_pos : ∀ i, 0 < depth i
  depth_buffer : ∀ i, modelDepth eps ≤ depth i
  scale_pos : ∀ i, 0 < scale i
  depth_tendsto : Filter.Tendsto depth Filter.atTop Filter.atTop
  scale_tendsto : Filter.Tendsto scale Filter.atTop Filter.atTop
  carrier_eq : ∀ i, (interval i).carrier = Set.Icc (-(2 * depth i)) 0
  regular_eq : ∀ i, (interval i).regular = Set.Ioo (-(2 * depth i)) 0
  connected : ∀ i, ConnectedSpace (term i).M
  orientation : ∀ i, TangentOrientationSection (term i).M
  complete : ∀ i t, t ∈ (interval i).carrier → MetricComplete ((term i).atTime t)
  source_bound : ∀ i, ∃ C : ℝ, PointedFlowRmNormSqBounded (term i) C
  base_one : ∀ i, PointedFlowScalarAtBase (term i) 1
  noncollapse : ∀ i, ParabolicallyKappaNoncollapsedBelowScale
    (term i).S (modelNoncollapseFactor * kappa) (Real.sqrt (scale i) * sigma)
  pinching : ∀ i, PhiAlmostNonnegative (term i).S (interval i).carrier
    (DifferentialGeometry.Analysis.rescalePinchingFunction (scale i) Phi)
  higher_good : ∀ i t, t ∈ Set.Icc (-depth i) 0 → ∀ x,
    2 ≤ (term i).S.scalar t x → OrientedWitness (term i).S (orientation i) eps kappa x t

def BoundedAtDistance {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∃ C : ℝ, ∀ i, ∀ y,
    Geometry.Metric.metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho →
      (X.term i).S.scalar 0 y ≤ C

def TerminalDerivativeBounds {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) : Prop :=
  ∀ rho : ℝ, 0 < rho → ∀ a : ℕ, ∃ C : ℝ, ∀ i, ∀ y,
    Geometry.Metric.metricDistance ((X.term i).S.base.metric 0) (X.term i).basepoint y ≤ rho →
      curvDerivNorm (I := Topology.Manifold.ThreeSpaceModel) a ((X.term i).S.base.metric 0) y ≤ C

def _root_.DifferentialGeometry.CheegerGromovCompactness.subsequenceMaps {X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (k : ℕ → ℕ) (hk : StrictMono k) :
    PointedRiemannianConvergenceMaps X P (f ∘ k) where
  partialDiffeomorph i := F.partialDiffeomorph (k i)
  source_exhausts := F.source_exhausts.comp_subseq hk
  base_mem i := F.base_mem (k i)
  basepoint_map i := F.basepoint_map (k i)

theorem blowup_limit_nonnegative {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) (f : ℕ → ℕ) (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) P f)
    (conv : MetricConvergenceData F)
    (canonical_domains : ∀ k,
      conv.domain k = CanonicalMetricCompactness.canonicalSourceData F k) :
    SecLower P.metric 0 Set.univ := by
  let Y : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel := X.toFlowSequence.atTime 0
  have hQ : Filter.Tendsto (fun k => X.scale (f k)) Filter.atTop Filter.atTop :=
    X.scale_tendsto.comp hf.tendsto_atTop
  have hpin : ∀ i (y : (Y.obj i).M),
      curvatureOperatorLowerBoundAt (Y.obj i).metric y
        (metricAlgebraicCurvatureTensorAt (Y.obj i).metric y)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (X.scale i) Phi (metricScalarAt (Y.obj i).metric y)) := by
    intro i y
    have h0 : (0:ℝ) ∈ (X.interval i).carrier := by
      rw [X.carrier_eq i]
      exact ⟨by linarith [X.depth_pos i], le_rfl⟩
    have h := X.pinching i 0 h0 y
    have hval : ((X.term i).S.base.rm04 (0:ℝ)) y =
        metricRm04At ((X.term i).S.base.metric 0) y := by
      simp only [SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term i).S.scalar (0:ℝ) y =
        metricScalarAt ((X.term i).S.base.metric 0) y := by
      simp only [SolutionOn.scalar, SolutionFamily.scalar]
    simp only [Y, FlowSequence.atTime, PointedFlowData.atTime, SolutionOn.family_metric]
    refine fun n c v w => ?_
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hmain := sectional_nonnegative_of_pointed_admissible_pinching
    (X := Y) (L := P) (F := F)
    conv canonical_domains hPhi X.scale (fun i => X.scale_pos i) hQ hpin
  intro x _ v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := Topology.Manifold.ThreeSpaceModel) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hmain x v w

structure TerminalLimit {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) where
  space : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  maps : PointedRiemannianConvergenceMaps (X.toFlowSequence.atTime 0) space subseq
  converges : MetricConvergenceData maps
  canonical_domains : ∀ k,
    converges.domain k = CanonicalMetricCompactness.canonicalSourceData maps k
  capture : MetricSourceCapture maps
  precompact : ∀ i, IsCompact (closure (maps.partialDiffeomorph i).source)
  connected_domains : ∀ i, IsConnected (maps.partialDiffeomorph i).source
  nested : ∀ i, closure (maps.partialDiffeomorph i).source ⊆
    (maps.partialDiffeomorph (i + 1)).source
  connected : ConnectedSpace space.M
  orientation : TangentOrientationSection space.M
  orientation_preserved : ∀ i y, y ∈ (maps.partialDiffeomorph i).source →
    ∃ hf : Function.Bijective (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (maps.partialDiffeomorph i) y),
      PreservesTangentOrientationAt orientation (X.orientation (subseq i))
        (maps.partialDiffeomorph i) y hf
  complete : MetricComplete space
  nonnegative : SecLower space.metric 0 Set.univ
  scalar_one : metricScalarAt space.metric space.basepoint = 1
  scalar_bound : ∃ C : ℝ, ∀ x, metricScalarAt space.metric x ≤ C
  noncollapse : ∃ kappa' : ℝ, 0 < kappa' ∧ MetricNoncollapsed space kappa' (Set.Ioc 0 1)

structure BackwardExtension {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} (L : TerminalLimit X)
    (D : RealTimeInterval) where
  solution : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := L.space.M) D
  isSolution : IsSolutionOn solution
  terminal : solution.base.metric 0 = L.space.metric
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  convergence : ConvergesOn (subsequenceMaps L.maps subseq strictMono) solution
  complete : ∀ t ∈ D.carrier,
    MetricComplete { L.space with metric := solution.base.metric t }
  nonnegative : ∀ t ∈ D.carrier, SecLower (solution.base.metric t) 0 Set.univ
  compact_time_bound : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ D.carrier →
    ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x, FlowMetricBall.rmNormSq solution t x ≤ C

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric.Convergence

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem metricNoncollapsed_atTime_of_spatiallyKappaNoncollapsedBelowScale
    {D : RealTimeInterval} (F : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel D)
    {kappa radius : ℝ}
    (h : SpatiallyKappaNoncollapsedBelowScale F.S kappa radius)
    {s : ℝ} (hs : s ∈ D.carrier) :
    MetricNoncollapsed (F.atTime s) kappa (Ioc 0 radius) := by
  intro y r hr hrpos hcurv
  let B : FlowMetricBall F.S ⟨s, hs⟩ := ⟨y, r, hrpos⟩
  have hB : B.IsSpatiallyRmControlled := hcurv
  have hvol := (h.2 ⟨s, hs⟩ B hr.2 hB).2
  rw [ENNReal.ofReal_mul' (pow_nonneg hrpos.le 3), ENNReal.ofReal_pow hrpos.le]
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  simp only [hdim, B, FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
    volumeMeasureOn_eq_metric, SolutionOn.family_metric, PointedFlowData.atTime,
    riemannianBallOf] at hvol ⊢
  with_unfolding_all exact hvol

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
