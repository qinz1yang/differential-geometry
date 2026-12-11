module

public import DifferentialGeometry.Geometry.Comparison.Soul.PositiveEuclidean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackPointSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimSelectedInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimTerminalFlat
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimUniformLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLinePrecompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedCompactMetricBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TimeLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedFlowSlices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.InjectivityRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalCurvatureTrichotomy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalNormalizedNeck
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open _root_.Bundle Filter _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance klimSelectedLimitSourceTopology : TopologicalSpace F.M := F.topology
local instance klimSelectedLimitSourceCharted : ChartedSpace H F.M := F.charted
local instance klimSelectedLimitSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance klimSelectedLimitSourceT2 : T2Space F.M := F.t2
local instance klimSelectedLimitSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem terminalCurvatureNormalizedFlowSeq_klim_ancient_limit_geometry
    {kappa : ℝ} (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3) (x : ℕ → F.M) (r : ℕ → ℝ)
    (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z, (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal <
      r i → F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (phi : ℕ → ℕ) (hphi : StrictMono phi)
    (Phi : PointedCGHMaps (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ)
      (L.atTime (I := I) 0) phi)
    (hconnected : @ConnectedSpace L.M L.topology)
    (hcomplete : ∀ t ≤ 0, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t))
    (hconv : ∀ t ≤ 0,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
          (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
            (L := L) (phi := phi) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x hQ)
            (L := L) (phi := phi) t) k) :
    IsAncientKappaSolution (I := I) kappa L ∧
      PointedFlowScalarAtBase (I := I) L 1 ∧
      PointedFlowScalarBounded (I := I) L 4 ∧
      PointedFlowRmNormSqBounded (I := I) L 48 := by
  let X := terminalCurvatureNormalizedFlowSeq F hK x hQ
  have htime : X.D.carrier = Set.Iic (0 : ℝ) := by
    change DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier = Set.Iic (0 : ℝ)
    simp
  have hsource (i : ℕ) : KLim kappa (X.term i) :=
    KLim.curvatureNormalizedFlow F hK
      0 (F.S.scalar 0 (x i)) (hQ i)
      (by simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0))
      (x i) rfl
  have hlocalInput : ∀ A : ℝ, ∀ᶠ i in atTop, ∀ t ∈ X.D.carrier,
      ∀ z : (X.term i).M,
        (riemannianEDistOf (I := I) ((X.term i).S.metric 0)
          (X.term i).basepoint z).toReal ≤ A →
            0 ≤ (X.term i).S.scalar t z ∧ (X.term i).S.scalar t z ≤ 4 := by
    intro A
    filter_upwards [hexpand (eventually_gt_atTop A)] with i hi
    intro t ht z hz
    change F.M at z
    let g : SmoothRiemannianMetric I F.M := ((X.atZero (I := I)).obj i).metric
    have hcomm : riemannianEDistOf (I := I) g z (x i) =
        riemannianEDistOf (I := I) g (x i) z := by
      let _ : RiemannianBundle (fun y : F.M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      change Manifold.riemannianEDist I z (x i) = Manifold.riemannianEDist I (x i) z
      exact Manifold.riemannianEDist_comm (I := I) (x := z) (y := x i)
    have hz' : (riemannianEDistOf (I := I) g z (x i)).toReal ≤ A := by
      rw [hcomm]
      exact hz
    exact terminalCurvatureNormalizedFlowSeq_scalar_bound F hK x hQ i (r i)
      (hlocal i) (by simpa only [htime, Set.mem_Iic] using ht) z (hz'.trans_lt hi)
  have hlimit := ancientKappaThree_of_uniformly_bounded_KLim_limit X L Phi hdim rfl
    4 (by norm_num) hsource
    (terminalCurvatureNormalizedFlowSeq_scalar_base F hK x hQ) hphi
    hlocalInput hconnected
    (fun t ht => hcomplete t (by simpa only [htime, Set.mem_Iic] using ht))
    (fun t ht => hconv t (by simpa only [htime, Set.mem_Iic] using ht))
  norm_num at hlimit
  exact hlimit

end

section

open _root_.Bundle Filter _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance klimSelectedFlowTopology : TopologicalSpace F.M := F.topology
local instance klimSelectedFlowCharted : ChartedSpace H F.M := F.charted
local instance klimSelectedFlowSmooth : IsManifold I ∞ F.M := F.smooth
local instance klimSelectedFlowT2 : T2Space F.M := F.t2
local instance klimSelectedFlowSigma : SigmaCompactSpace F.M := F.sigmaCompact

variable {kappa : ℝ}

omit [I.Boundaryless] in
private theorem KLim.metric_zero_le (hK : KLim kappa F) {s : ℝ} (hs : s ≤ 0)
    (x : F.M) (v : TangentSpace I x) :
    (F.S.metric 0).inner x v v ≤ (F.S.metric s).inner x v v := by
  have hRic : ∀ q ∈ Set.Ioo s 0, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt q y (vec2 w w) := by
    intro q hq y w
    have hqmem : q ∈ D.carrier := by
      simpa only [hK.carrier_eq, Set.mem_Iic] using hq.2.le
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.metric q) y).mpr
    intro n c a b
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
      hK.nonnegativeCurvatureOperator q hqmem y n c a b
  have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior F.S F.isSolution
    (a := s) (b := 0)
    (fun q hq => by simpa only [hK.carrier_eq, Set.mem_Iic] using hq.2)
    (fun q hq => by simpa only [hK.regular_eq, Set.mem_Iio] using hq.2)
    hRic x v
  exact hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs

omit [I.Boundaryless] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem klimSelectedFlow_edist_comm
    (g : SmoothRiemannianMetric I F.M) (y z : F.M) :
    riemannianEDistOf (I := I) g y z = riemannianEDistOf (I := I) g z y := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I y z = Manifold.riemannianEDist I z y
  exact Manifold.riemannianEDist_comm (I := I) (x := y) (y := z)

omit [I.Boundaryless] in
private theorem eventually_terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ i in atTop, ∀ s ≤ (0 : ℝ), ∀ z : F.M,
      @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
          (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
          (x i) z ≤ ENNReal.ofReal A →
        ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) s z ≤
          48 := by
  filter_upwards [hexpand.eventually_gt_atTop A] with i hi
  intro s hs z hz
  let g : @SmoothRiemannianMetric E _ _ H _ I F.M F.topology F.charted F.smooth :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  have hdist : (riemannianEDistOf (I := I) g z (x i)).toReal <
      r i * Real.sqrt (F.S.scalar 0 (x i)) := by
    exact (congrArg ENNReal.toReal (klimSelectedFlow_edist_comm F g z (x i))).trans_lt
      ((ENNReal.toReal_le_of_le_ofReal hA hz).trans_lt hi)
  exact terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
    F hK hdim x hQ i (r i) (hlocal i) hs z hdist

private theorem exists_terminalCurvatureNormalizedFlowSeq_klim_three_ancient_limit
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    (hlarge : ∀ i, 1 / 4 < r i * Real.sqrt (F.S.scalar 0 (x i))) :
    let Y := terminalCurvatureNormalizedFlowSeq F hK x hQ
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) Y (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ≤ (0 : ℝ), DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ≤ (0 : ℝ),
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
              (Phi.atTime (X := Y) (L := L) (phi := phi) t),
            (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
                  (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) := D.topology
              let _ : ChartedSpace H
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
                  (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) := D.charted
              let _ : IsManifold I ∞
                (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I)
                  (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let Y := terminalCurvatureNormalizedFlowSeq F hK x hQ
  have hterms (i : ℕ) : KLim kappa (Y.term i) :=
    KLim.curvatureNormalizedFlow F hK
      0 (F.S.scalar 0 (x i)) (hQ i)
      (by simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0))
      (x i) rfl
  let hinj : FlowScaleInjectivityBound (I := I) Y :=
    terminalCurvatureNormalizedFlowSeq_klim_three_baseInjBound F hK hdim
      x r hQ hlocal hlarge
  have hlocalInput : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (Y.term i).M := (Y.term i).topology
        let _ : ChartedSpace H (Y.term i).M := (Y.term i).charted
        let _ : IsManifold I ∞ (Y.term i).M := (Y.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (Y.term i).M,
          riemannianEDistOf (I := I) ((Y.term i).S.metric 0)
              (Y.term i).basepoint z ≤ ENNReal.ofReal A →
            (Y.term i).rmNormSq (I := I) t z ≤ K := by
    intro A hA T _hT
    refine ⟨48, by norm_num, ?_⟩
    filter_upwards [eventually_terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
      F hK hdim x r hQ hlocal hexpand hA.le] with i hi
    intro t ht z hz
    change F.M at z
    exact hi t ht.2 z hz
  have hlowerInput : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (Y.term i).M := (Y.term i).topology
        let _ : ChartedSpace H (Y.term i).M := (Y.term i).charted
        let _ : IsManifold I ∞ (Y.term i).M := (Y.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (Y.term i).M, ∀ v : TangentSpace I z,
          c * ((Y.term i).S.metric 0).inner z v v ≤
            ((Y.term i).S.metric t).inner z v v := by
    intro T _hT
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro i
    dsimp only
    intro t ht z v
    have horder := KLim.metric_zero_le (Y.term i) (hterms i) ht.2 z v
    simpa only [one_mul] using horder
  obtain ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconvergence⟩ :=
    exists_local_ancient_flow_compactness Y rfl
      (terminalCurvatureNormalizedFlowSeq_complete F hK x hQ)
      (terminalCurvatureNormalizedFlowSeq_connected F hK x hQ)
      hinj hlocalInput hlowerInput
  refine ⟨L, phi, hphi, Phi, hconnected, ?_, ?_⟩
  · intro t ht
    exact hcomplete t (by change t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier; simpa using ht)
  · intro t ht
    exact hconvergence t (by change t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier; simpa using ht)

end

section

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.HopfRinow
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance klimPositiveTopology : TopologicalSpace F.M := F.topology
local instance klimPositiveCharted : ChartedSpace H F.M := F.charted
local instance klimPositiveSmooth : IsManifold I ∞ F.M := F.smooth
private local instance klimPositiveT2 : T2Space F.M := F.t2
private local instance klimPositiveSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance klimPositiveTangentT2 : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

private theorem KLim.three_terminal_bddAbove_of_positive
    {kappa : ℝ} (hK : KLim kappa F) (hdim : Module.finrank ℝ E = 3)
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I)
      (F.S.metric 0)) : BddAbove (Set.range (F.S.scalar 0)) := by
  classical
  by_contra hunbounded
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hK.connected
  let _ : NoncompactSpace F.M := noncompactSpace_of_terminal_scalar_unbounded F hunbounded
  let g : SmoothRiemannianMetric I F.M := F.S.metric 0
  have hcomplete : RiemannianMetricComplete (I := I) g :=
    ⟨hK.complete 0 (by
      simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0))⟩
  let _ : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let _ : T3Space F.M := inferInstance
  let _ : RiemannianBundle (fun z : F.M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun z : F.M => TangentSpace I z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro z v w; rfl⟩⟩
  let _ : EMetricSpace F.M := EMetricSpace.ofRiemannianMetric I F.M
  let _ : CompleteSpace F.M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g := fun z v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g z v
  let _ : MetricSpace F.M := riemMetricSpace (I := I) (M := F.M)
  let _ : ProperSpace F.M := properSpace_riemMetric (I := I) hcomplete.complete g hEnorm
  let _ : IsRiemannianManifold I F.M := ⟨fun z w => by
    rw [edist_dist, riemMetric_dist_eq (I := I)]
    exact ENNReal.ofReal_toReal (DifferentialGeometry.Geometry.Exponential.riemannianEDist_ne_top (I := I) z w)⟩
  obtain ⟨_soul, eSource, _⟩ :=
    DifferentialGeometry.Geometry.Comparison.Soul.exists_diffeomorph_euclidean_three_of_positiveSectionalCurvature
      g hEnorm hsec hdim
  have hEuclidean : Nonempty (F.M ≃ₘ⟮I, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) :=
    ⟨eSource⟩
  obtain ⟨x, r, hQ, _hr, hQescape, _hQr, hexpand, hescape, hscaled,
      _hratio, hlocal, _hbackward, _hlocalAll⟩ :=
    exists_harnack_terminal_blowup_sequence F hK hunbounded F.basepoint
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hexpand.eventually_gt_atTop (1 / 4))
  let shift : ℕ → ℕ := fun i => N + i
  have hshift : StrictMono shift := fun i j hij => Nat.add_lt_add_left hij N
  let x' : ℕ → F.M := x ∘ shift
  let r' : ℕ → ℝ := r ∘ shift
  let hQ' : ∀ i, 0 < F.S.scalar 0 (x' i) := fun i => hQ (shift i)
  have hlocal' (i : ℕ) (z : F.M)
      (hz : (riemannianEDistOf (I := I) g z (x' i)).toReal < r' i) :
      F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x' i) := hlocal (shift i) z hz
  have hexpand' : Tendsto (fun i => r' i * Real.sqrt (F.S.scalar 0 (x' i)))
      atTop atTop := hexpand.comp hshift.tendsto_atTop
  have hlarge (i : ℕ) : 1 / 4 < r' i * Real.sqrt (F.S.scalar 0 (x' i)) :=
    hN (shift i) (Nat.le_add_right N i)
  obtain ⟨L, phi, hphi, Phi, hconnected, hcompleteL, hconv⟩ :=
    exists_terminalCurvatureNormalizedFlowSeq_klim_three_ancient_limit
      F hK hdim x' r' hQ' hlocal' hexpand' hlarge
  have hcanonical : ∀ t ≤ 0,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
          (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x' hQ')
            (L := L) (phi := phi) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x' hQ')
            (L := L) (phi := phi) t) k := by
    intro t ht
    obtain ⟨C, hC, _⟩ := hconv t ht
    exact ⟨C, hC⟩
  obtain ⟨hL, _hbase, _hscalar, _hRm⟩ :=
    terminalCurvatureNormalizedFlowSeq_klim_ancient_limit_geometry
      F hK hdim x' r' hQ' hlocal' hexpand' L phi hphi Phi
      hconnected hcompleteL hcanonical
  obtain ⟨C0, hC0⟩ := hcanonical 0 le_rfl
  obtain ⟨mark, _e, _hmarked, _hmetric, hnecks⟩ :=
    terminalCurvatureNormalizedFlowSeq_limit_eventually_spatialNeckWitness
      F L hK hL hdim F.basepoint x' hQ'
      (hescape.comp hshift.tendsto_atTop) (hscaled.comp hshift.tendsto_atTop)
      hphi (Phi.atTime (X := terminalCurvatureNormalizedFlowSeq F hK x' hQ')
        (L := L) (phi := phi) 0) C0 hC0 hEuclidean
  obtain ⟨k0, hk0⟩ := hnecks DifferentialGeometry.Geometry.Neck.spatialNeckControlEpsilon DifferentialGeometry.Geometry.Neck.spatialNeckControlEpsilon_pos
  have hwitness (j : ℕ) :
      Nonempty (DifferentialGeometry.Geometry.Neck.SpatialNeck.SpatialNeckWitness g mark (x' (phi (k0 + j))) DifferentialGeometry.Geometry.Neck.spatialNeckControlEpsilon) := by
    obtain ⟨W, _⟩ := hk0 (k0 + j) (Nat.le_add_right k0 j)
    exact ⟨W⟩
  let W := fun j => Classical.choice (hwitness j)
  have htail : StrictMono (fun j : ℕ => k0 + j) :=
    fun i j hij => Nat.add_lt_add_left hij k0
  have hdiverges : Tendsto (fun j => metricScalarAt (I := I) g
      (x' (phi (k0 + j)))) atTop atTop :=
    ((hQescape.comp hshift.tendsto_atTop).comp hphi.tendsto_atTop).comp htail.tendsto_atTop
  exact DifferentialGeometry.Geometry.Neck.not_tendsto_scalar_spatialNeck_centers W hEnorm le_rfl hsec hdiverges

end

section

open DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance threeBoundedTopology : TopologicalSpace F.M := F.topology
local instance threeBoundedCharted : ChartedSpace H F.M := F.charted
local instance threeBoundedSmooth : IsManifold I ∞ F.M := F.smooth
local instance threeBoundedT2 : T2Space F.M := F.t2
local instance threeBoundedSigma : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] terminalTrichotomyInhabited
  terminalTrichotomyLocallyPathConnected
  terminalTrichotomySemilocallySimplyConnected

theorem KLim.three_terminal_scalar_bddAbove_of_rankOne {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hrankOne : ∀ _P : TerminalSurfaceProduct (I := I) (F.S.metric 0),
      BddAbove (Set.range (F.S.scalar 0))) :
    BddAbove (Set.range (F.S.scalar 0)) := by
  rcases klim_terminal_curvature_trichotomy F hK hdim with hpos | hflat | hprod
  · exact hK.three_terminal_bddAbove_of_positive F hdim hpos
  · exact absurd hflat (hK.not_terminal_flat F hdim)
  · exact hprod.elim hrankOne

theorem KLim.scalar_bounded_of_rankOne {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hrankOne : ∀ _P : TerminalSurfaceProduct (I := I) (F.S.metric 0),
      BddAbove (Set.range (F.S.scalar 0))) :
    ∃ C : ℝ, PointedFlowScalarBounded (I := I) F C := by
  obtain ⟨C, hC⟩ :=
    hK.three_terminal_scalar_bddAbove_of_rankOne F hdim hrankOne
  exact ⟨C, hK.scalarBounded_of_terminal_bound fun x => hC (Set.mem_range_self x)⟩

theorem KLim.isAncientKappaSolution_of_rankOne {kappa : ℝ}
    (hK : KLim (I := I) kappa F) (hdim : Module.finrank ℝ E = 3)
    (hrankOne : ∀ _P : TerminalSurfaceProduct (I := I) (F.S.metric 0),
      BddAbove (Set.range (F.S.scalar 0))) :
    IsAncientKappaSolution (I := I) kappa F := by
  obtain ⟨C, hC⟩ :=
    hK.three_terminal_scalar_bddAbove_of_rankOne F hdim hrankOne
  exact hK.toIsAncientKappaSolution fun x => hC (Set.mem_range_self x)

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
