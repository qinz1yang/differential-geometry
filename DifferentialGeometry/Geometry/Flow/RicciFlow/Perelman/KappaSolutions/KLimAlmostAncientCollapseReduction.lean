module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructureReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimInstance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KappaSeedFrontierConsolidation
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Comparison.Volume.EuclideanUnitBall
public import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.AllScales

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.DifferentialGeometry.Manifold Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance seedCollapseInputTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance seedCollapseInputCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance seedCollapseInputSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance seedCollapseInputC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance seedCollapseInputT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
local instance seedCollapseInputSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact
private local instance seedCollapseInputTangentT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle
private local instance seedCollapseInputMeasurable {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : MeasurableSpace F.M := borel F.M
private local instance seedCollapseInputBorel {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : BorelSpace F.M := ⟨rfl⟩

omit [I.Boundaryless] in
def KLimAlmostAncientCollapseBallBound (kappa eps A L : ℝ) : Prop :=
  ∀ (D : Analysis.TimeInterval.RealTimeInterval) (F : PointedFlowData.{u, uE, uH} (I := I) D),
    KLim (I := I) kappa F → ∀ (x : F.M) (Q r : ℝ),
    0 < Q → F.S.scalar 0 x = Q → 0 < r →
    (∀ t : ℝ, t ≤ 0 → ∀ z : F.M,
      z ∈ riemannianBallOf (I := I) (F.S.metric 0) x r →
        F.S.scalar t z ≤ 2 * Q) →
    L ≤ r ^ 2 * Q →
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.metric 0)
        (riemannianBallOf (I := I) (F.S.metric 0) x (A / Real.sqrt Q)) ≤
      ENNReal.ofReal eps * ENNReal.ofReal ((A / Real.sqrt Q) ^ 3)

omit [I.Boundaryless] in
def KLimAlmostAncientCollapseEpsilonWitness (kappa eps : ℝ) : Prop :=
  ∃ A L : ℝ, 1 ≤ A ∧ A ^ 2 ≤ L ∧
    KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L

omit [I.Boundaryless] in
def KLimAlmostAncientCollapseFields (kappa : ℝ) : Prop :=
  ∀ eps : ℝ, 0 < eps →
    KLimAlmostAncientCollapseEpsilonWitness.{u, uE, uH} (I := I) kappa eps

omit [I.Boundaryless] in
theorem kLimAlmostAncientCollapse_iff_fields {kappa : ℝ} :
    KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa ↔
      KLimAlmostAncientCollapseFields.{u, uE, uH} (I := I) kappa := by
  constructor
  · intro h eps heps
    obtain ⟨A, L, hA, hAL, hbound⟩ := h eps heps
    exact ⟨A, L, hA, hAL, hbound⟩
  · intro h eps heps
    obtain ⟨A, L, hA, hAL, hbound⟩ := h eps heps
    exact ⟨A, L, hA, hAL, hbound⟩

omit [I.Boundaryless] in
theorem kLimAlmostAncientCollapseFields_of_nonpos {kappa : ℝ} (h : kappa ≤ 0) :
    KLimAlmostAncientCollapseFields.{u, uE, uH} (I := I) kappa :=
  (kLimAlmostAncientCollapse_iff_fields (I := I)).1
    (kLimAlmostAncientCollapse_of_nonpos (I := I) h)

omit [I.Boundaryless] in
def KLimSeedAncientLimitSequence (kappa : ℝ)
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) : Prop :=
  X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval ∧ (∀ i, KLim (I := I) kappa (X.term i)) ∧
    Module.finrank ℝ E = 3 ∧
    (∀ i, seedTerminalUnitVolume (X.term i) = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 / 2)

omit [I.Boundaryless] in
def PointedCGHFlowLimitConvergence (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ) : Prop :=
  StrictMono phi ∧
  ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
    (let _ : TopologicalSpace L.M := L.topology
     ConnectedSpace L.M) ∧
    (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
    ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k) ∧
        (∀ k,
          let D := C.domain k
          let _ : TopologicalSpace
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.topology
          let _ : ChartedSpace H
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.charted
          let _ : IsManifold I ∞
            (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) (Phi.atTime (L := L) t) k) := D.smooth
          D.referenceMetric = D.limitMetric)

omit [I.Boundaryless] in
def PointedCGHFlowLimit (X : PointedFlowSeq.{u, uE, uH} (I := I)) : Prop :=
  ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
    PointedCGHFlowLimitConvergence.{u, uE, uH} (I := I) X L phi

omit [I.Boundaryless] in
def KLimSeedAncientLimitFields (kappa : ℝ) : Prop :=
  ∀ X : PointedFlowSeq.{u, uE, uH} (I := I),
    KLimSeedAncientLimitSequence.{u, uE, uH} (I := I) kappa X →
      PointedCGHFlowLimit.{u, uE, uH} (I := I) X

omit [I.Boundaryless] in
theorem kLimSeedAncientLimit_iff_fields {kappa : ℝ} :
    KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa ↔
      KLimSeedAncientLimitFields.{u, uE, uH} (I := I) kappa := by
  constructor
  · intro h X hX
    exact h X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2
  · intro h X hD hK hdim hvolume
    exact h X ⟨hD, hK, hdim, hvolume⟩

omit [I.Boundaryless] in
def KLimAncientKappaSeedSequence (kappa : ℝ)
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) : Prop :=
  X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval ∧
    (∀ i, IsAncientKappaSolution (I := I) kappa (X.term i)) ∧
    Module.finrank ℝ E = 3 ∧
    (∀ i, seedTerminalUnitVolume (X.term i) = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 / 2)

theorem kLimSeedAncientLimitSequence_of_ancientKappaSeedSequence {kappa : ℝ}
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (h : KLimAncientKappaSeedSequence.{u, uE, uH} (I := I) kappa X) :
    KLimSeedAncientLimitSequence.{u, uE, uH} (I := I) kappa X := by
  obtain ⟨hD, hAncient, hdim, hvolume⟩ := h
  exact ⟨hD, fun i => ancientKappaThree_toKLim (I := I) (X.term i) (hAncient i) hdim,
    hdim, hvolume⟩

omit [I.Boundaryless] in
theorem kLimSeedAncientLimit_of_nonpos {kappa : ℝ} (h : kappa ≤ 0) :
    KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa := by
  intro X _hD hK _hdim _hvolume
  exact absurd (hK 0).kappa_pos (not_lt.mpr h)

omit [I.Boundaryless] in
theorem kLimSeedAncientLimitFields_of_nonpos {kappa : ℝ} (h : kappa ≤ 0) :
    KLimSeedAncientLimitFields.{u, uE, uH} (I := I) kappa :=
  (kLimSeedAncientLimit_iff_fields (I := I)).1 (kLimSeedAncientLimit_of_nonpos (I := I) h)

omit [I.Boundaryless] in
def KLimExceptFlatness {D : Analysis.TimeInterval.RealTimeInterval} (kappa : ℝ)
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : Prop :=
  2 ≤ Module.finrank ℝ E ∧ 0 < kappa ∧ D.carrier = Set.Iic 0 ∧
  D.regular = Set.Iio 0 ∧
  (let _ : TopologicalSpace F.M := F.topology
   ConnectedSpace F.M) ∧
  (∀ t ∈ D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (F.atTime (I := I) t)) ∧
  (∀ t ∈ D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) F t) ∧
  PointedFlowNoncollapsedAllScales (I := I) F kappa ∧
  (∀ t ∈ D.carrier, ∀ (x : F.M) (V : TangentSpace I x),
    0 ≤ derivWithin (fun s : ℝ => F.S.scalar s x) D.carrier t +
      2 * (F.S.metric t).inner x
        (DifferentialGeometry.Geometry.Operator.Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) F.S) t (F.S.scalar t) x) V +
      2 * metricRicci (I := I) (M := F.M) (F.S.metric t) x (vec2 V V))

omit [I.Boundaryless] in
theorem kLimExceptFlatness_of_kLim {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (hK : KLim (I := I) kappa F) : KLimExceptFlatness.{u, uE, uH} (I := I) kappa F :=
  ⟨hK.dimension_ge_two, hK.kappa_pos, hK.carrier_eq, hK.regular_eq, hK.connected,
    hK.complete, hK.nonnegativeCurvatureOperator, hK.noncollapsed, hK.traceHarnack⟩

omit [I.Boundaryless] in
theorem kLim_of_kLimExceptFlatness_and_notFlat {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (h : KLimExceptFlatness.{u, uE, uH} (I := I) kappa F)
    (hnotflat : PointedFlowNotFlat (I := I) F) : KLim (I := I) kappa F where
  dimension_ge_two := h.1
  kappa_pos := h.2.1
  carrier_eq := h.2.2.1
  regular_eq := h.2.2.2.1
  connected := h.2.2.2.2.1
  complete := h.2.2.2.2.2.1
  nonnegativeCurvatureOperator := h.2.2.2.2.2.2.1
  noncollapsed := h.2.2.2.2.2.2.2.1
  notFlat := hnotflat
  traceHarnack := h.2.2.2.2.2.2.2.2

omit [I.Boundaryless] in
theorem kLim_iff_kLimExceptFlatness_and_notFlat {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ} :
    KLim (I := I) kappa F ↔
      KLimExceptFlatness.{u, uE, uH} (I := I) kappa F ∧
        PointedFlowNotFlat (I := I) F :=
  ⟨fun hK => ⟨kLimExceptFlatness_of_kLim hK, hK.notFlat⟩,
    fun h => kLim_of_kLimExceptFlatness_and_notFlat h.1 h.2⟩

theorem euclideanFlatFlow_kLimExceptFlatness {kappa : ℝ} (hkappa : 0 < kappa)
    (hvolume : ENNReal.ofReal kappa ≤ DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3) :
    KLimExceptFlatness.{0, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa euclideanFlatFlow := by
  refine ⟨?_, hkappa, rfl, rfl, inferInstance, ?_, ?_, ?_, ?_⟩
  · norm_num [finrank_euclideanSpace, Fintype.card_fin]
  · exact fun _t _ht => (euclideanMetric_complete (E := ThreeSpace)).complete
  · exact fun t _ht => euclideanFlatFlow_nonnegativeCurvatureOperator t
  · exact euclideanFlatFlow_noncollapsed hkappa hvolume
  · exact fun t ht x V => euclideanFlatFlow_traceHarnack t ht x V

theorem euclideanFlatFlow_seedTerminalUnitVolume :
    seedTerminalUnitVolume (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 := by
  rw [seedTerminalUnitVolume, euclideanFlatFlow_metric]
  rw [DifferentialGeometry.Geometry.Comparison.Volume.euclideanMetric_ball_volume (0 : ThreeSpace) (r := 1) one_pos]
  simp

theorem kLimLocalCurvatureBound_of_seedAncientLimit_and_almostAncientCollapse
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa) :
    KLimLocalCurvatureBound.{u, uE, uH} (I := I) kappa :=
  kLimLocalCurvatureBound_of_harnackCollapseBound (I := I) hdim
    (kLimHarnackCollapseBound_of_seedAncientLimit_and_almostAncientCollapse
      (I := I) hdim hseed hcollapse)

theorem kLimLocalCurvatureBound_of_seedAncientLimit_and_almostAncientCollapse_of_nonpos
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ} (h : kappa ≤ 0) :
    KLimLocalCurvatureBound.{u, uE, uH} (I := I) kappa :=
  kLimLocalCurvatureBound_of_seedAncientLimit_and_almostAncientCollapse (I := I) hdim
    (kLimSeedAncientLimit_of_nonpos (I := I) h)
    (kLimAlmostAncientCollapse_of_nonpos (I := I) h)

theorem kLimTerminalDerivativeBound_of_seedAncientLimit_and_almostAncientCollapse
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa) :
    KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa :=
  kLimTerminalDerivativeBound_of_harnackCollapseBound (I := I) hdim
    (kLimHarnackCollapseBound_of_seedAncientLimit_and_almostAncientCollapse
      (I := I) hdim hseed hcollapse)

theorem kLimTerminalDerivativeBound_of_seedAncientLimit_and_almostAncientCollapse_of_nonpos
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ} (h : kappa ≤ 0) :
    KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa :=
  kLimTerminalDerivativeBound_of_seedAncientLimit_and_almostAncientCollapse (I := I) hdim
    (kLimSeedAncientLimit_of_nonpos (I := I) h)
    (kLimAlmostAncientCollapse_of_nonpos (I := I) h)

theorem boundedAtDistanceShell_of_seedAncientLimit_and_almostAncientCollapse_and_blowupBridge
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hseed : KLimSeedAncientLimit.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hcollapse : KLimAlmostAncientCollapse.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa)
    (hbridge : KLimBlowupLimitBridge.{u} kappa sigma Phi) :
    BoundedAtDistanceShell.{u} kappa sigma Phi :=
  boundedAtDistanceShell_of_terminalDerivativeBoundShell
    (exists_terminalDerivativeBounds_of_kLimTerminalDerivativeBound_and_blowupBridge
      (kLimTerminalDerivativeBound_of_seedAncientLimit_and_almostAncientCollapse
        (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (by simp [ThreeSpace]) hseed hcollapse) hbridge)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u

theorem boundedAtDistanceShell_of_modelCurvatureBoundNearBase_and_noSubsequenceCurvatureEscape
    {kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (hmod : CanonicalNeighborhood.ModelCurvatureBoundNearBase.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel kappa)
    (hsigma : 0 < sigma) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hescape : CanonicalNeighborhood.NoSubsequenceCurvatureEscapeShell.{u} kappa sigma Phi) :
    CanonicalNeighborhood.BoundedAtDistanceShell.{u} kappa sigma Phi := by
  obtain ⟨epsStar, r, hepsStar, hr, hbound⟩ :=
    CanonicalNeighborhood.exists_pos_curvatureBoundedWithin_of_modelScale hmod
  exact CanonicalNeighborhood.boundedAtDistanceShell_of_noSubsequenceCurvatureEscapeShell
    ⟨epsStar, r, hepsStar, hr, fun eps heps hle X =>
      hbound eps heps hle sigma hsigma Phi hPhi X⟩ hescape

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle _root_.MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem kappaNoncollapsedBelowScale_iff_spatially_of_rmControlled
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {kappa rho : ℝ}
    (hreg : ∀ (t : D.FlowTime) (B : Noncollapsing.FlowMetricBall S t),
      B.radius ≤ rho → B.IsSpatiallyRmControlled → B.IsRmControlled) :
    Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho ↔
      SpatiallyKappaNoncollapsedBelowScale S D kappa rho :=
  ⟨fun h => ⟨h.1, fun t B hr hs => h.2 t B hr (hreg t B hr hs)⟩,
    fun h => kappaNoncollapsedBelowScale_of_spatially h⟩

theorem kappaNoncollapsedBelowScale_of_kappaNoncollapsedOnAllScales
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {kappa rho : ℝ}
    (h : KappaNoncollapsedOnAllScales S D kappa) (hrho : 0 < rho) :
    Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho :=
  (kappa_noncollapsed_on_all_scales_iff.mp h).2 rho hrho

namespace KappaSolutions

local instance reductionPointedTopology
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance reductionPointedCharted
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance reductionPointedSmooth
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance reductionPointedC1
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance reductionPointedT2
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
local instance reductionPointedSigma
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

theorem kappa_pos_of_pointedFlowNoncollapsedAllScales
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (time : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.FlowTime D)
    (B : Noncollapsing.FlowMetricBall (I := I) (M := F.M) F.S time)
    (hB : B.IsSpatiallyRmControlled)
    (h : CanonicalNeighborhood.PointedFlowNoncollapsedAllScales (I := I) F kappa) : 0 < kappa :=
  (h time B hB).1

theorem pointedFlowNoncollapsedAllScales_iff_forall_belowScale
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ} :
    CanonicalNeighborhood.PointedFlowNoncollapsedAllScales (I := I) F kappa ↔
      ∀ rho : ℝ, 0 < rho →
        SpatiallyKappaNoncollapsedBelowScale (I := I) (M := F.M) F.S D kappa rho := by
  constructor
  · intro h rho hrho
    exact ⟨hrho, fun t B _ hr => h t B hr⟩
  · intro h t B hr
    exact (h B.radius B.radius_pos).2 t B le_rfl hr

theorem kappaNoncollapsedOnAllScales_of_pointedFlowNoncollapsedAllScales
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ} (hkappa : 0 < kappa)
    (h : CanonicalNeighborhood.PointedFlowNoncollapsedAllScales (I := I) F kappa) :
    KappaNoncollapsedOnAllScales (I := I) (M := F.M) F.S D kappa :=
  ⟨hkappa, fun t B hB => h t B (B.isSpatiallyRmControlled_of_isRmControlled hB)⟩

end KappaSolutions

end DifferentialGeometry.RicciFlow.Perelman

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.DifferentialGeometry.Manifold Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

omit [I.Boundaryless] in
theorem kLimAlmostAncientCollapse_iff_ballBound (kappa : ℝ) :
    KLimAlmostAncientCollapse.{u, uE, uH} (I := I) kappa ↔
      ∀ eps : ℝ, 0 < eps →
        ∃ A L : ℝ, 1 ≤ A ∧
          KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L := by
  constructor
  · intro h eps heps
    obtain ⟨A, L, hA, _hAL, hbound⟩ := h eps heps
    exact ⟨A, L, hA, hbound⟩
  · intro h eps heps
    obtain ⟨A, L, hA, hbound⟩ := h eps heps
    refine ⟨A, max L (A ^ 2), hA, le_max_right _ _, ?_⟩
    intro D F hK x Q r hQ hxQ hr hlocal hscale
    exact hbound D F hK x Q r hQ hxQ hr hlocal ((le_max_left L (A ^ 2)).trans hscale)

omit [I.Boundaryless] in
theorem kLimAlmostAncientCollapseFields_iff_ballBound (kappa : ℝ) :
    KLimAlmostAncientCollapseFields.{u, uE, uH} (I := I) kappa ↔
      ∀ eps : ℝ, 0 < eps →
        ∃ A L : ℝ, 1 ≤ A ∧
          KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L :=
  (kLimAlmostAncientCollapse_iff_fields (I := I)).symm.trans
    (kLimAlmostAncientCollapse_iff_ballBound (I := I) kappa)

theorem kLimHarnackCollapseBound_of_seedAncientLimit_and_ballBound
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : ∀ eps : ℝ, 0 < eps →
      ∃ A L : ℝ, 1 ≤ A ∧
        KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L) :
    KLimHarnackCollapseBound.{u, uE, uH} (I := I) kappa :=
  kLimHarnackCollapseBound_of_seedAncientLimit_and_almostAncientCollapse (I := I) hdim hseed
    ((kLimAlmostAncientCollapse_iff_ballBound (I := I) kappa).2 hcollapse)

theorem kLimLocalCurvatureBound_of_seedAncientLimit_and_ballBound
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : ∀ eps : ℝ, 0 < eps →
      ∃ A L : ℝ, 1 ≤ A ∧
        KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L) :
    KLimLocalCurvatureBound.{u, uE, uH} (I := I) kappa :=
  kLimLocalCurvatureBound_of_harnackCollapseBound (I := I) hdim
    (kLimHarnackCollapseBound_of_seedAncientLimit_and_ballBound (I := I) hdim hseed hcollapse)

theorem kLimTerminalDerivativeBound_of_seedAncientLimit_and_ballBound
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : ∀ eps : ℝ, 0 < eps →
      ∃ A L : ℝ, 1 ≤ A ∧
        KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L) :
    KLimTerminalDerivativeBound.{u, uE, uH} (I := I) kappa :=
  kLimTerminalDerivativeBound_of_harnackCollapseBound (I := I) hdim
    (kLimHarnackCollapseBound_of_seedAncientLimit_and_ballBound (I := I) hdim hseed hcollapse)

theorem modelCurvatureBoundNearBase_of_seedAncientLimit_and_ballBound
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hseed : KLimSeedAncientLimit.{u, uE, uH} (I := I) kappa)
    (hcollapse : ∀ eps : ℝ, 0 < eps →
      ∃ A L : ℝ, 1 ≤ A ∧
        KLimAlmostAncientCollapseBallBound.{u, uE, uH} (I := I) kappa eps A L) :
    ModelCurvatureBoundNearBase.{u, uE, uH} I kappa :=
  CanonicalNeighborhood.modelCurvatureBoundNearBase_of_harnackCollapseBound (I := I) hdim
    (kLimHarnackCollapseBound_of_seedAncientLimit_and_ballBound (I := I) hdim hseed hcollapse)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology.Homotopy.LoopModel
open CanonicalNeighborhood
open scoped _root_.DifferentialGeometry.Manifold ContDiff _root_.Topology ENNReal

universe u

theorem not_pointedFlowNoncollapsedAllScales_euclideanFlatFlow_of_nonpos
    {kappa : ℝ} (h : kappa ≤ 0) :
    ¬ PointedFlowNoncollapsedAllScales (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow kappa := by
  intro hnc
  let time : DifferentialGeometry.Geometry.Neck.ancientTimeInterval.FlowTime :=
    ⟨(0 : ℝ), by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, Set.mem_Iic] using (le_refl (0 : ℝ))⟩
  let B : Noncollapsing.FlowMetricBall (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := ThreeSpace) euclideanFlatFlow.S time :=
    ⟨0, 1, zero_lt_one⟩
  have hctrl : B.IsSpatiallyRmControlled := by
    intro x _hx
    have hrm : Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow.S (time : ℝ) x = 0 := by
      have hflat : euclideanFlatFlow.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (time : ℝ) x = 0 :=
        euclideanFlatFlow_rmNormSq (time : ℝ) x
      simpa only [PointedFlowData.rmNormSq, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric]
        using hflat
    change (1 : ℝ) ^ 4 *
      Noncollapsing.FlowMetricBall.rmNormSq (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow.S (time : ℝ) x ≤ 1
    rw [hrm]
    norm_num
  exact absurd (hnc time B hctrl).1 (not_lt.mpr h)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
