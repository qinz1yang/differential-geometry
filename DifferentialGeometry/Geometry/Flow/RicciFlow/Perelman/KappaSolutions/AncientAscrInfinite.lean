module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinker
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.NoncompactLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerCover
public import DifferentialGeometry.Geometry.Comparison.Volume.Cylinder
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientVolumeRatioInvariant
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedAVR
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Curvature.AsymptoticScalarCurvature
public import DifferentialGeometry.Geometry.Curvature.Bounds.NonnegativeCurvatureScalarNorm
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StandardHarnackLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_noncompact_backward_three_shrinker_cover
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : @NoncompactSpace F.M F.topology)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : Inhabited L.M := ⟨L.basepoint⟩
         let _ : LocallyPathConnectedSpace L.M := by
           let _ : LocallyPathConnectedSpace H :=
             I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
           exact ChartedSpace.locallyPathConnectedSpace H L.M
         let _ : SemilocallySimplyConnectedSpace L.M :=
           manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)
         ConnectedSpace L.M ∧ NoncompactSpace L.M ∧
         ∃ Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover L.M,
           ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
             (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (x, s))
                 (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
                 (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
               2 * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
                 x v w + a * b) := by
  obtain ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hgeometry⟩ :=
    exists_backward_slice_asymptotic_shrinker F hF tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : Inhabited L.M := ⟨L.basepoint⟩
  let _ : LocallyPathConnectedSpace L.M := by
    let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    exact ChartedSpace.locallyPathConnectedSpace H L.M
  let _ : SemilocallySimplyConnectedSpace L.M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)
  obtain ⟨hconnected, hnonflat, f, hsoliton⟩ := hgeometry
  let _ : ConnectedSpace L.M := hconnected
  have hlimitNoncompact := pointedLimit_noncompact_of_connected_noncompact_sources Phi
    (fun _ => hF.connected) (fun _ => hnoncompact)
  let _ : NoncompactSpace L.M := hlimitNoncompact
  have hmetricComplete : RiemannianMetricComplete (I := I) L.metric := ⟨hcomplete⟩
  obtain ⟨Psi, hproduct⟩ := complete_noncompact_three_shrinker_universal_cover_cylinder
    (I := I) L.metric f (by norm_num : (0 : ℝ) < 1) hdim hmetricComplete hsoliton hnonflat
  refine ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete,
    hconnected, hlimitNoncompact, Psi, ?_⟩
  intro x s v w a b
  simpa only [div_one] using hproduct x s v w a b

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

theorem exists_noncompact_backward_three_limit_avr_zero
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : @NoncompactSpace F.M F.topology)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) ∧
        (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : SigmaCompactSpace L.M := L.sigmaCompact
         ConnectedSpace L.M ∧ NoncompactSpace L.M ∧
           ∀ p : L.M, DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric p = 0) := by
  obtain ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hgeometry⟩ :=
    exists_noncompact_backward_three_shrinker_cover F hF hdim hnoncompact tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let _ : Inhabited L.M := ⟨L.basepoint⟩
  let _ : LocallyPathConnectedSpace L.M := by
    let _ : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    exact ChartedSpace.locallyPathConnectedSpace H L.M
  let _ : SemilocallySimplyConnectedSpace L.M :=
    manifold_semilocallySimplyConnectedSpace (I := I) (M := L.M)
  obtain ⟨hconnected, hnoncompactLimit, Psi, hproduct⟩ := hgeometry
  let _ : ConnectedSpace L.M := hconnected
  let h : SmoothRiemannianMetric (𝓡 2) SphereTwo :=
    scaleMetric 2 (by norm_num) (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  have hprod : ∀ (x : SphereTwo) (s : ℝ) (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) L.metric).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        h.inner x v w + a * b := by
    intro x s v w a b
    simpa only [h, scaleMetric_inner] using hproduct x s v w a b
  refine ⟨q, L, phi, hphi, Phi, C, hdomain, hreference, hcomplete,
    hconnected, hnoncompactLimit, ?_⟩
  intro p
  exact DifferentialGeometry.Geometry.Riemannian.VolumeComparison.cylinderCover_asymptoticVolumeRatio_eq_zero (I := I) L.metric hdim h Psi hprod p

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance ancientAscrTopology : TopologicalSpace F.M := F.topology
local instance ancientAscrCharted : ChartedSpace H F.M := F.charted
local instance ancientAscrSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientAscrT2 : T2Space F.M := F.t2
local instance ancientAscrSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance ancientAscrTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

theorem ancientKappaThree_terminal_ascr_eq_top {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnoncompact : NoncompactSpace F.M) (p : F.M) :
    asymptoticScalarCurvatureRatio (I := I) (F.S.base.metric 0) p = ⊤ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NoncompactSpace F.M := hnoncompact
  by_contra hfinite
  have hcomplete (t : ℝ) (ht : t ≤ 0) :
      RiemannianMetricComplete (I := I) (F.S.base.metric t) := ⟨hF.complete t ht⟩
  have hoperator (t : ℝ) (ht : t ≤ 0) (x : F.M) :
      metricAlgebraicCurvatureTensorAt (I := I) (F.S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := F.M) := by
    apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
    intro n c v w
    have h := hF.nonnegativeCurvatureOperator t ht x n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval,
      metricAlgebraicCurvatureTensorAt, tensor04StandardAt, SolutionFamily.rm04,
      metricRm04_apply] using h
  have hRicBelow (t : ℝ) (ht : t ≤ 0) :
      RicciBoundedBelow (I := I) (F.S.base.metric t) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (F.S.base.metric t) x (hoperator t ht x) v
  have hnc : ∀ (x : F.M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) (F.S.base.metric 0) x r,
        r ^ 4 * normSq0S (I := I) (F.S.base.metric 0) y 4
          (metricRm04At (I := I) (F.S.base.metric 0) y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)
          (riemannianBallOf (I := I) (F.S.base.metric 0) x r) := by
    intro x r hr hcontrol
    let time : ancientTimeInterval.FlowTime := ⟨0, by simp⟩
    let ball : FlowMetricBall F.S time := ⟨x, r, hr⟩
    have hball : ball.IsSpatiallyRmControlled := by
      intro y hy
      simpa only [ball, time, FlowMetricBall.rmNormSq, SolutionFamily.rm04,
        metricRm04_apply, SolutionOn.family] using hcontrol y hy
    exact (hF.noncollapsed time ball hball).2
  let v := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.base.metric 0) p
  have hv : 0 < v :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.asymptoticVolumeRatio_pos_of_asymptoticScalarCurvatureRatio_ne_top
      (F.S.base.metric 0) (hcomplete 0 le_rfl) (hoperator 0 le_rfl) kappa hF.kappa_pos hnc p hfinite
  have hdecay := scalar_decay_of_ascr_ne_top (F.S.base.metric 0) p hfinite
  have hK := ancientKappaThree_toKLim F hF hdim
  have htime (t : ℝ) (ht : t < 0) :
      DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (F.S.base.metric t) p = v := by
    exact ancient_asymptoticVolumeRatio_eq_of_later_scalar_decay F.S F.isSolution
      (by omega) hcomplete hoperator hK.traceHarnack ht le_rfl p hdecay
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau : ∀ i, 0 < tau i := by
    intro i
    dsimp only [tau]
    positivity
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  obtain ⟨q, L, phi, _, Phi, C, _, hreference, hcompleteLimit, hgeometry⟩ :=
    exists_noncompact_backward_three_limit_avr_zero F hF hdim hnoncompact tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  obtain ⟨_, _, hzero⟩ := hgeometry
  have hsource (i : ℕ) :
      v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (M := F.M)
        ((backwardSliceSequence F tau htau q).obj i).metric (q i) := by
    change v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I)
      (scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i)) (F.S.base.metric (-tau i))) (q i)
    rw [DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_scaleMetric]
    have hbase : DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (F.S.base.metric (-tau i)) (q i) =
        DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (F.S.base.metric (-tau i)) p := by
      exact
        DifferentialGeometry.Geometry.Riemannian.VolumeComparison.asymptoticVolumeRatio_basepoint_eq
          (F.S.base.metric (-tau i))
          (hcomplete (-tau i) (neg_nonpos.mpr (htau i).le))
          (hRicBelow (-tau i) (neg_nonpos.mpr (htau i).le)) (q i) p
    rw [hbase, htime (-tau i) (neg_lt_zero.mpr (htau i))]
  have hlower := DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_lower_of_pointed_metric_convergence
    C hreference hcompleteLimit v (fun i => by
      exact hsource i)
  have hlower' : v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric L.basepoint := by
    exact hlower
  rw [show DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio L.metric L.basepoint = 0 from hzero L.basepoint] at hlower'
  exact (not_le_of_gt hv) hlower'

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
