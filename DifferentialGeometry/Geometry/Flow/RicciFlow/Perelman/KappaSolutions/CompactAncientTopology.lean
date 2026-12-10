module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.OrientedCylinderExclusion
public import DifferentialGeometry.Geometry.Neck.PositiveComponent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceSmoothModels
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactDiagonalCap
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackwardDiagonalChain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardCylinderNecks
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceCurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerMassClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NonroundBackwardShrinker
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticReducedVolumeStrictBound
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization.Defs
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianHamiltonNormalization
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianRigidity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMetricNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointTerminalExistence
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMassRigidity
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonTimeReflection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardForwardNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Fields.Open.HalfLineComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerCylinderModels
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Fields.Open.AncientHalfLineLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderBranch
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticReducedVolumeCovering
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientSphericalCover
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryCylinderMass
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLineMetricData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLocalCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.LocalFlowInjectivity

public section

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

theorem nonempty_poleEndpointRescaledFlowSeq_baseInjBound
    (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A) :
    Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowScaleInjectivityBound (I := I)
      (poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma)) := by
  obtain ⟨C, hC, hlocal⟩ := exists_poleEndpointRescaledFlowSeq_local_curvature_bound
    F hcar hreg b hbmem tau q hsigma (fun _ => kappa) hancient p hbase 1 zero_le_one
  let Y := poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Foundations.nonempty_flowScaleInjectivityBound_of_noncollapsed_unit_curvature Y
    (by change (0 : ℝ) ≤ 0; exact le_rfl) hF.kappa_pos hC
    (fun _ => hF.connected)
    (fun i => poleEndpointRescaledFlowSeq_noncollapsed F hcar hreg b hbmem
      tau q hsigma kappa hF.noncollapsed i)
    (fun i => poleEndpointRescaledFlowSeq_nonnegativeCurvatureOperator F hcar hreg b hbmem
      tau q hsigma hF.nonnegativeCurvatureOperator i le_rfl)
  intro i x hx
  apply hlocal i 0 le_rfl x
  convert hx.le using 1; rfl

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

section Inner

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_complete_halfLineMetricConvergenceData_of_poleEndpoint_redLength_bound
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (b : ℝ) (hbmem : b ∈ D.carrier)
    (tau : ℕ → ℝ) (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma).term i))
    {A : ℝ} (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma).term i).S
      0 p (q i) 1 ≤ A) :
    let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧ ∃ (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps Y P phi)
        (R : SmoothRiemannianMetric I P.M),
        R = P.metric ∧ RiemannianMetricComplete R ∧
        ∃ (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi)
          (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
          (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
          ConnectedSpace P.M ∧ ∀ t : ℝ, t ≤ 0 →
            MetricComplete ({ P with metric := co.gInf t } : PointedRiemannianManifold I) := by
  intro Y
  have hYcomplete : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.FlowMetricComplete Y :=
    poleEndpointRescaledFlowSeq_complete F hF.carrier_eq hF.regular_eq
      b hbmem tau q hsigma (fun t ht => ⟨hF.complete t ht⟩)
  have hYconnected : ∀ i, ConnectedSpace (Y.term i).M := fun _ => hF.connected
  obtain ⟨hinj⟩ := nonempty_poleEndpointRescaledFlowSeq_baseInjBound
    F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma hF hancient p hbase
  have hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (Y.term i).M,
        riemannianEDistOf ((Y.term i).S.metric 0) (Y.term i).basepoint x ≤
          ENNReal.ofReal A → (Y.term i).rmNormSq (I := I) t x ≤ K := by
    intro A hA T _
    obtain ⟨K, hK, hcurv⟩ := exists_poleEndpointRescaledFlowSeq_local_curvature_bound
      F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma
        (fun _ => kappa) hancient p hbase A hA.le
    refine ⟨K, hK, Eventually.of_forall ?_⟩
    intro i t ht x hx
    exact hcurv i t ht.2 x hx
  have hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (Y.term i).M,
        ∀ v : TangentSpace I x,
          c * ((Y.term i).S.metric 0).inner x v v ≤
            ((Y.term i).S.metric t).inner x v v := by
    intro T _
    refine ⟨1, zero_lt_one, Eventually.of_forall ?_⟩
    intro i t ht x v
    have hRic : ∀ s ∈ Ioo t 0, ∀ y : (Y.term i).M, ∀ w : TangentSpace I y,
        0 ≤ (Y.term i).S.ricciAt s y (vec2 w w) := by
      intro s hs y w
      apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) ((Y.term i).S.metric s) y).mpr
      intro n c a d
      simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
        poleEndpointRescaledFlowSeq_nonnegativeCurvatureOperator
          F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma
          hF.nonnegativeCurvatureOperator i hs.2.le y n c a d
    have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior
      (Y.term i).S (Y.term i).isSolution (a := t) (b := 0)
      (fun s hs => hs.2) (fun s hs => hs.2) hRic x v
    simpa only [one_mul] using hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  exact Compactness.Limits.exists_complete_halfLineMetricConvergenceData_of_local_curvature_bound
    Y rfl hYcomplete hYconnected hinj hlocal hlower

end Inner

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem poleEndpointRescaledFlowSeq_parabolicRescale_metric
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (i : ℕ) (s : ℝ) :
    scaleMetric ((tau i + b) / tau i) (div_pos (hsigma i) (htau i))
      (((poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma).term i).S.metric
        (s / ((tau i + b) / tau i))) =
      scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i))
        (F.S.metric (-tau i + tau i * s)) := by
  erw [poleEndpointRescaledFlowSeq_metric]
  have htime : -tau i + (tau i + b) * (s / ((tau i + b) / tau i)) =
      -tau i + tau i * s := by field_simp [(htau i).ne', (hsigma i).ne']
  rw [htime]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change ((tau i + b) / tau i) * ((tau i + b)⁻¹ *
    (F.S.metric (-tau i + tau i * s)).inner x v w) =
      (tau i)⁻¹ * (F.S.metric (-tau i + tau i * s)).inner x v w
  field_simp [(htau i).ne', (hsigma i).ne']

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_backwardSlice_parabolic_comparison
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {phi : ℕ → ℕ}
    (hphi : StrictMono phi)
    (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma) P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (T : ℝ) (hT : 0 < T) (K : Set P.M) (hK : IsCompact K)
    (order : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
      co.gInf
      (fun s => scaleMetric (tau (phi (co.φ i)))⁻¹ (inv_pos.mpr (htau (phi (co.φ i))))
        (F.S.metric (-tau (phi (co.φ i)) + tau (phi (co.φ i)) * s)))
      (Phi.map (co.φ i)) K (Icc (-T) 0) order eps) := by
  let c : ℕ → ℝ := fun i => (tau (phi (co.φ i)) + b) / tau (phi (co.φ i))
  have hc (i : ℕ) : 0 < c i := div_pos (hsigma (phi (co.φ i))) (htau (phi (co.φ i)))
  have htauTop : Tendsto (fun i => tau (phi (co.φ i))) atTop atTop :=
    hescape.comp (hphi.tendsto_atTop.comp co.strictMono.tendsto_atTop)
  have hctop : Tendsto c atTop (𝓝 1) := by
    have heq : c = fun i => 1 + b / tau (phi (co.φ i)) := by
      funext i
      dsimp only [c]
      rw [add_div, div_self (htau (phi (co.φ i))).ne']
    rw [heq]
    simpa only [add_zero] using tendsto_const_nhds.add (htauTop.const_div_atTop b)
  filter_upwards [co.eventually_parabolicRescale_fixed_metric_comparison (htgt := htgt) Phi rfl rfl
    c hc hctop T hT K hK order eps heps] with i hi
  obtain ⟨C⟩ := hi
  have hsource : (fun s => scaleMetric (c i) (hc i)
      (((poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma).term
        (phi (co.φ i))).S.metric (s / c i))) =
      (fun s => scaleMetric (tau (phi (co.φ i)))⁻¹ (inv_pos.mpr (htau (phi (co.φ i))))
        (F.S.metric (-tau (phi (co.φ i)) + tau (phi (co.φ i)) * s))) := by
    funext s
    exact poleEndpointRescaledFlowSeq_parabolicRescale_metric F b hbmem tau htau q hsigma
      (phi (co.φ i)) s
  rw [hsource] at C
  exact ⟨C⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_backwardScaledMetric_comparison
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {phi : ℕ → ℕ}
    (hphi : StrictMono phi)
    (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma) P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (K : Set P.M) (hK : IsCompact K) (order : ℕ) (eps : ℝ) (heps : 0 < eps) :
    ∀ᶠ i in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
      (backwardScaledMetric F.S (tau (phi (co.φ i))) (htau (phi (co.φ i))))
      (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let L : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M) := { metric := co.gInf }
  have hL : IsSolutionOn L DifferentialGeometry.Geometry.Neck.ancientTimeInterval := co.isSolutionOn (htgt := htgt) Phi rfl Subset.rfl
  filter_upwards [co.eventually_backwardSlice_parabolic_comparison (htgt := htgt) F b hbmem tau htau hescape
    q hsigma hphi Phi 2 (by norm_num) K hK order eps heps] with i hi
  obtain ⟨C⟩ := hi
  let v := phi (co.φ i)
  have htime : -tau v ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := neg_nonpos.mpr (htau v).le
  let S := curvatureNormalizedSolution F.S (-tau v) (tau v)⁻¹ (inv_pos.mpr (htau v))
  have hS : IsSolutionOn S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) := isSolutionOn_curvatureNormalizedSolution F.S F.isSolution rfl rfl
    (-tau v) (tau v)⁻¹ (inv_pos.mpr (htau v)) htime
  have hsource : S.metric = fun s => scaleMetric (tau v)⁻¹ (inv_pos.mpr (htau v))
      (F.S.metric (-tau v + tau v * s)) := by
    funext s
    change scaleMetric (tau v)⁻¹ (inv_pos.mpr (htau v))
      (F.S.metric (parabolicTime (-tau v) (tau v)⁻¹ s)) = _
    rw [parabolicTime, div_inv_eq_mul, mul_comm s]
  have hmap : MapsTo (fun s : ℝ => 1 - s) (Icc (1 : ℝ) 3) (Icc (-2 : ℝ) 0) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  let C0 : DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.metric S.metric (Phi.map (co.φ i)) K
      (Icc (-2 : ℝ) 0) order eps := by rw [hsource]; exact C
  have hdiff : ∀ n s, s ∈ Icc (1 : ℝ) 3 → ∀ y ∈ K,
      ∀ w : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        DifferentiableWithinAt ℝ (fun r => C0.jet n r y w) (Icc (-2 : ℝ) 0) (1 - s) := by
    intro n s hs y hy w
    exact (metricComparison_hasDerivWithinAt S hS L hL rfl rfl C0 (by norm_num)
      le_rfl n _ (hmap hs) y hy w).differentiableWithinAt
  let C' := C0.reflectTime 1 (Icc (1 : ℝ) 3) (uniqueDiffOn_Icc (by norm_num)) hmap hdiff
  have heq : (fun s => scaleMetric (tau v)⁻¹ (inv_pos.mpr (htau v))
      (F.S.metric (-tau v + tau v * (1 - s)))) = backwardScaledMetric F.S (tau v) (htau v) := by
    funext s
    dsimp only [backwardScaledMetric]
    congr 2
    ring
  change DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => co.gInf (1 - s))
    (fun s => S.metric (1 - s)) (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps at C'
  rw [hsource, heq] at C'
  exact ⟨C'⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_shrinker_limit
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi)
      (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
      (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
      IsSolutionOn ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) Neck.ancientTimeInterval ∧
      (∃ f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : Convergence.MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  classical
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨b, hb, hbmem, q, N, hsigma, _heta, _htop, htauTop, _hsigmaTop,
      hbound, hancient, _hmetric⟩ := exists_poleRescaledFlowSeq_tail_of_ancient F hF p tau hescape
  let tauN : ℕ → ℝ := fun i => tau (i + N)
  let qN : ℕ → F.M := fun i => q (i + N)
  let U := poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tauN qN hsigma
  have hbase : ∀ i, redLength (U.term i).S 0 p (qN i) 1 ≤
      (Module.finrank ℝ ThreeSpace : ℝ) / 2 := by
    intro i
    have hscale := redLength_parabolic F.S b (tauN i + b)⁻¹ b (tauN i + b)
      (inv_pos.mpr (hsigma i)) (hsigma i).le p (qN i)
    have heq : redLength (U.term i).S 0 p (qN i) 1 =
        redLength F.S b p (qN i) (tauN i + b) := by
      change redLength (parabolicSolution F.S b (tauN i + b)⁻¹
        (inv_pos.mpr (hsigma i))) 0 p (qN i) 1 = _
      simpa only [parabolicBackward, sub_self, mul_zero,
        inv_mul_cancel₀ (show tauN i + b ≠ 0 from (hsigma i).ne')] using hscale
    rw [heq]
    exact hbound i
  obtain ⟨P, phi, hphi, Phi, R, hRP, hR, bf, hsrc, htgt, co, hconn, hcomplete⟩ :=
    exists_complete_halfLineMetricConvergenceData_of_poleEndpoint_redLength_bound
      F hF p b hbmem tauN qN hsigma hancient hbase
  let _ : ConnectedSpace P.M := hconn
  have hcomplete0 := hcomplete 0 le_rfl
  obtain ⟨_psi, ellC, _hpsi, _hell, hf, hsol, hham, hpotential, hmass⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_poleEndpoint_terminal_normalized_soliton_of_ancient
      F hF.carrier_eq hF.regular_eq b hbmem tauN qN hsigma Phi R hR bf hsrc htgt co
        hcomplete0 inferInstance (fun _ => kappa) hancient hb hF p hbase htauTop hphi
  let f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯ :=
    ⟨fun y => ellC (y, (⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩ : Ici (1 : ℝ))), hf⟩
  have hnormalized : normalizedGradientRicciSoliton (co.gInf 0) f := by
    refine ⟨⟨hcomplete0⟩, hsol, ?_⟩
    intro y
    simpa only [hamiltonNormalized, normGradSqFun_def, one_mul] using hham y
  have hmasslt : normalizedShrinkerMass (co.gInf 0) f < 1 := by
    rw [hmass]
    exact asymptoticReducedVolume_lt_one_of_ancient F hF p hb
  have hscalar := normalizedGradientRicciSoliton_scalar_pos_of_mass_lt_one hnormalized hmasslt
  obtain ⟨Psi, hPsi, C, hC, _href⟩ :=
    exists_backwardSlice_canonical_metric_convergence_of_poleEndpoint
      F hF.carrier_eq hF.regular_eq b hbmem tauN (fun i => htau (i + N)) qN hsigma
        Phi R bf hsrc co hphi htauTop
  let Q : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := { P with metric := co.gInf 0 }
  let PsiOriginal : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) Q
      (fun i => phi (co.φ i) + N) :=
    { partialDiffeomorph := Psi.partialDiffeomorph
      source_exhausts := Psi.source_exhausts
      base_mem := Psi.base_mem
      basepoint_map := Psi.basepoint_map }
  obtain ⟨COriginal, hCOriginal, hrefOriginal⟩ :=
    exists_metricConvergenceData_canonicalSourceData PsiOriginal (by
      intro K hK order eps heps
      obtain ⟨i0, hi0⟩ := C.converges K hK order eps heps
      refine ⟨i0, fun i hi => ?_⟩
      have hh := (hi0 i hi).2
      exact (congrArg (fun D => D.derivNormSupOn K order < eps) (hC i)).mp hh)
  have hback : ∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
        (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
        (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps) := by
    intro K hK order eps heps
    exact co.eventually_backwardScaledMetric_comparison (htgt := htgt) F b hbmem tauN (fun i => htau (i + N))
      htauTop qN hsigma hphi Phi K hK order eps heps
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    ?_⟩
  refine ⟨hphi, hRP, hR, hconn, hcomplete, co.isSolutionOn (htgt := htgt) Phi rfl Subset.rfl,
    ⟨f, hsol, hpotential, hmass, hmasslt⟩, hscalar, ?_,
    hback, PsiOriginal, hPsi, COriginal, hCOriginal, hrefOriginal⟩
  intro a c hac hc K hK order eps heps
  have hh := co.eventually_metric_comparison (htgt := htgt) Phi rfl Subset.rfl hac hc K hK order eps heps
  filter_upwards [hh] with i hi
  have heq : (fun s => ((poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq
      b hbmem tauN qN hsigma).term (phi (co.φ i))).S.metric s) =
      (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
        (inv_pos.mpr (hsigma (phi (co.φ i))))
        (F.S.metric (-tau (phi (co.φ i) + N) +
          (tau (phi (co.φ i) + N) + b) * s))) := by
    funext s
    exact poleEndpointRescaledFlowSeq_metric F hF.carrier_eq hF.regular_eq
      b hbmem tauN qN hsigma (phi (co.φ i)) s
  exact heq ▸ hi

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} I Neck.ancientTimeInterval}

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "Cyl" => S2 × ℝ
local notation "CI" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)

namespace ShrinkingCylinderCover

theorem metric_inner_eq_sub_two_mul_ricci
    (C : ShrinkingCylinderCover F) (t : ℝ) (ht : t ≤ 0)
    (x : F.M) (v w : TangentSpace I x) :
    (F.S.metric t).inner x v w =
      (F.S.metric 0).inner x v w -
        2 * t * ricciTensor (F.S.metric 0) x v w := by
  let g0 : SmoothRiemannianMetric CI Cyl :=
    (scaleMetric (2 * C.extinctionTime)
      (mul_pos (by norm_num) C.extinctionTime_pos) gS).prod (euclideanMetric (E := ℝ))
  have hpull : localPullMetric (F.S.metric 0) C.projection C.projection_local = g0 := by
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨y, s⟩ ⟨a, b⟩ ⟨c, d⟩
    calc
      _ = (F.S.metric 0).inner (C.projection (y, s))
          (mfderiv CI I C.projection (y, s) (a, b))
          (mfderiv CI I C.projection (y, s) (c, d)) :=
        localPullMetric_inner (F.S.metric 0) C.projection
          C.projection_local (y, s) (a, b) (c, d)
      _ = (2 * C.extinctionTime) * (gS).inner y a c + b * d := by
        have hh := C.projection_metric 0 le_rfl y s a c b d
        change (F.S.metric 0).inner (C.projection (y, s))
          (mfderiv CI I C.projection (y, s) (a, b))
          (mfderiv CI I C.projection (y, s) (c, d)) = _ at hh
        simpa only [sub_zero] using hh
      _ = g0.inner (y, s) (a, b) (c, d) := by
        dsimp only [g0]
        erw [SmoothRiemannianMetric.prod_inner, scaleMetric_inner]
        change (2 * C.extinctionTime) * (gS).inner y a c + b * d =
          (2 * C.extinctionTime) * (gS).inner y a c + inner ℝ b d
        rw [Real.inner_apply]
  have hricci (z : Cyl) (a b : TangentSpace CI z) :
      ricciTensor (F.S.metric 0) (C.projection z)
          (mfderiv CI I C.projection z a) (mfderiv CI I C.projection z b) =
        (gS).inner z.1 a.1 b.1 := by
    calc
      _ = ricciTensor (localPullMetric (F.S.metric 0) C.projection
          C.projection_local) z a b :=
        (ricciTensor_localPull (F.S.metric 0) C.projection
          C.projection_local z a b).symm
      _ = ricciTensor g0 z a b :=
        congrArg (fun g => ricciTensor g z a b) hpull
      _ = (gS).inner z.1 a.1 b.1 := by
        change ricciTensor ((scaleMetric (2 * C.extinctionTime)
          (mul_pos (by norm_num) C.extinctionTime_pos) gS).prod
          (euclideanMetric (E := ℝ))) z a b = _
        rw [ricciTensor_productMetric]
        erw [ricciTensor_scaleMetric, roundMetric_ricciTensor, euclideanMetric_ricciTensor]
        norm_num
  obtain ⟨z, rfl⟩ := C.surjective x
  let d := C.projection_local.mfderivToContinuousLinearEquiv
    (by decide : (∞ : WithTop ℕ∞) ≠ 0) z
  obtain ⟨a, ha⟩ := d.surjective v
  obtain ⟨b, hb⟩ := d.surjective w
  have hcoe := C.projection_local.mfderivToContinuousLinearEquiv_coe
    (by decide : (∞ : WithTop ℕ∞) ≠ 0) z
  have hda : mfderiv CI I C.projection z a = v := by
    exact (congrArg (fun f => f a) hcoe).symm.trans ha
  have hdb : mfderiv CI I C.projection z b = w := by
    exact (congrArg (fun f => f b) hcoe).symm.trans hb
  have htensor : (F.S.metric t).inner (C.projection z)
      (mfderiv CI I C.projection z a) (mfderiv CI I C.projection z b) =
      (2 * (C.extinctionTime - t)) * (gS).inner z.1 a.1 b.1 + a.2 * b.2 :=
    C.projection_metric t ht z.1 z.2 a.1 b.1 a.2 b.2
  have hzero : (F.S.metric 0).inner (C.projection z)
      (mfderiv CI I C.projection z a) (mfderiv CI I C.projection z b) =
      (2 * (C.extinctionTime - 0)) * (gS).inner z.1 a.1 b.1 + a.2 * b.2 :=
    C.projection_metric 0 le_rfl z.1 z.2 a.1 b.1 a.2 b.2
  have hevol : (F.S.metric t).inner (C.projection z)
      (mfderiv CI I C.projection z a) (mfderiv CI I C.projection z b) =
      (F.S.metric 0).inner (C.projection z)
        (mfderiv CI I C.projection z a) (mfderiv CI I C.projection z b) -
        2 * t * ricciTensor (F.S.metric 0) (C.projection z)
          (mfderiv CI I C.projection z a) (mfderiv CI I C.projection z b) := by
    rw [htensor, hzero, hricci]
    ring
  change (F.S.metric t).inner (C.projection z) v w =
    (F.S.metric 0).inner (C.projection z) v w -
      2 * t * ricciTensor (F.S.metric 0) (C.projection z) v w
  simpa only [hda, hdb] using hevol

end ShrinkingCylinderCover

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem poleEndpointRescaledFlowSeq_isAncientKappaSolution
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (i : ℕ) :
    IsAncientKappaSolution kappa
      ((poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma).term i) := by
  have htime : -tau i ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := neg_nonpos.mpr (htau i).le
  have hcurv : normSq0S (F.S.metric (-tau i)) (q i) 4 (F.S.rm04 (-tau i) (q i)) ≠ 0 := by
    intro hzero
    have hscalar := ancientKappa_scalar_pos F hF
      (neg_nonpos.mpr (htau i).le) (q i)
    have hbound := scalar_abs_le_rm (F.S.metric (-tau i)) (q i)
    change |F.S.scalar (-tau i) (q i)| ≤ _ * Real.sqrt
      (normSq0S (F.S.metric (-tau i)) (q i) 4 (F.S.rm04 (-tau i) (q i))) at hbound
    rw [hzero, Real.sqrt_zero, mul_zero] at hbound
    exact hscalar.not_ge ((le_abs_self _).trans hbound)
  exact isAncientKappaSolution_curvatureNormalizedFlow_of_rmNormSq_ne_zero F hF
    (-tau i) (tau i + b)⁻¹ (inv_pos.mpr (hsigma i)) htime (q i) le_rfl (q i) hcurv

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_isAncientKappaSolution
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (b : ℝ) (hbmem : b ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma) P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hconnected : ConnectedSpace P.M)
    (hcomplete : ∀ s ≤ (0 : ℝ), MetricComplete
      ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    {f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯}
    (hmodels : NoncompactShrinkerIsometryModels
      ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f) :
    IsAncientKappaSolution kappa (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl) := by
  apply co.pointedFlow_isAncientKappaSolution Phi rfl
    (poleEndpointRescaledFlowSeq_isAncientKappaSolution F hF b hbmem tau htau q hsigma)
    hconnected hcomplete (fun x => (hmodels.scalar_eq_one _ x).le)
  exact ⟨P.basepoint, by rw [hmodels.scalar_eq_one _ P.basepoint]; norm_num⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_metric_inner_eq_sub_two_mul_ricci
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (b : ℝ) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b)
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {phi : ℕ → ℕ}
    (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F rfl rfl b hbmem tau q hsigma) P phi)
    {R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M} {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hconnected : ConnectedSpace P.M) (hnoncompact : NoncompactSpace P.M)
    (hcomplete : ∀ s ≤ (0 : ℝ), MetricComplete
      ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    {f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯} (hsol : gradientRicciSoliton (co.gInf 0) f 1)
    (hmodels : NoncompactShrinkerIsometryModels
      ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f) :
    ∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
        2 * t * ricciTensor (co.gInf 0) x v w := by
  let _ : ConnectedSpace P.M := hconnected
  let _ : NoncompactSpace P.M := hnoncompact
  let _ : Inhabited P.M := ⟨P.basepoint⟩
  let _ : LocallyPathConnectedSpace P.M := ChartedSpace.locallyPathConnectedSpace ThreeSpace P.M
  let _ : SemilocallySimplyConnectedSpace P.M := manifold_semilocallySimplyConnectedSpace (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
  let G := co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl
  have hG := co.poleEndpoint_isAncientKappaSolution (htgt := htgt) F hF b hbmem tau htau q hsigma Phi
    hconnected hcomplete hmodels
  have hnonflat : ∃ x : P.M, metricScalarAt (co.gInf 0) x ≠ 0 :=
    ⟨P.basepoint, by rw [hmodels.scalar_eq_one _ P.basepoint]; norm_num⟩
  obtain ⟨d, hd⟩ := complete_noncompact_three_shrinker_universal_cover_cylinder (co.gInf 0) f
    (by norm_num : (0 : ℝ) < 1) (by simp [ThreeSpace]) ⟨hcomplete 0 le_rfl⟩ hsol hnonflat
  obtain ⟨x, v, w, hplane, hnull⟩ := cylinderCover_exists_null_plane (co.gInf 0) 2
    (by norm_num) d (by simpa only [div_one] using hd)
  obtain ⟨C, _hcases⟩ := ancientKappa_null_plane_cylinder_branch G hG
    (by simp [ThreeSpace]) 0 le_rfl x v w hplane (by
      change metricRm04StandardAt (co.gInf 0) x v w w v = 0
      exact hnull)
  exact C.metric_inner_eq_sub_two_mul_ricci

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_cylindrical_shrinker_limit_of_not_round
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi)
      (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
      (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
      IsSolutionOn ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) Neck.ancientTimeInterval ∧
      (∃ f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : Convergence.MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
      hphi, hRP, hR, hconn, hcomplete, hsolution, hf, htail⟩ :=
    exists_poleEndpoint_shrinker_limit F hF p tau htau hescape
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    hphi, hRP, hR, hconn, hcomplete, hsolution, ?_, htail⟩
  obtain ⟨hscalar, hcomparison, hback, Psi, hPsi, C, hC, href⟩ := htail
  obtain ⟨f, hsol, hnormal, hmass, hmasslt⟩ := hf
  let Q : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := { P with metric := co.gInf 0 }
  have hindex : StrictMono (fun i => phi (co.φ i) + N) :=
    fun i j hij => Nat.add_lt_add_right ((hphi.comp co.strictMono) hij) N
  have hcone := backwardSliceLimit_curvatureOperator_nonnegative F hF tau htau q Psi C hC
  have hnco : ∀ x : Q.M, ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt Q.metric x (v i) (w i) (w j) (v j) := by
    intro x
    exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      Q.metric x).mp (hcone x)
  have hnonflat : ∃ x : Q.M, metricScalarAt Q.metric x ≠ 0 :=
    ⟨P.basepoint, (hscalar P.basepoint).ne'⟩
  have hnoncompact : NoncompactSpace Q.M := backwardSliceShrinker_noncompact_of_not_round
    F (by simp [ThreeSpace]) hF.connected hnotround tau htau hescape q hindex Psi C hC
      hconn hnonflat hnco f hsol hnormal
  have hmodels := noncompactShrinkerIsometryModels_of_noncompact_of_nonflat_three_shrinker
    Q (by simp [ThreeSpace]) (hcomplete 0 le_rfl) hconn hnonflat hnco f hsol hnormal
      (not_compactSpace_iff.mpr hnoncompact)
  exact ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_cylindrical_flow_limit_of_not_round
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi)
      (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
      (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
      IsSolutionOn ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) Neck.ancientTimeInterval ∧
      (∃ f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f ∧
        ((∃ d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : Convergence.MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co, hco⟩ :=
    exists_poleEndpoint_cylindrical_shrinker_limit_of_not_round F hF hnotround p tau htau hescape
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co, ?_⟩
  obtain ⟨hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hscalar, hcomparison, hback,
      Psi, hPsi, C, hC, href⟩ := hco
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels⟩ := hf
  have hflow : ∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
        2 * t * ricciTensor (co.gInf 0) x v w :=
    co.poleEndpoint_metric_inner_eq_sub_two_mul_ricci (htgt := htgt) F hF b hbmem
      (fun i => tau (i + N)) (fun i => htau (i + N)) (fun i => q (i + N)) hsigma Phi
      hconn hnoncompact hcomplete hsol hmodels
  refine ⟨hphi, hRP, hR, hconn, hcomplete, hsolution, ?_, hscalar, ?_, hflow,
    hcomparison, hback, Psi, hPsi, C, hC, href⟩
  · exact ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels,
      hmodels.exists_shrinking_quotient_models _ hflow⟩
  · exact co.poleEndpoint_isAncientKappaSolution (htgt := htgt) F hF b hbmem (fun i => tau (i + N))
      (fun i => htau (i + N)) (fun i => q (i + N)) hsigma Phi hconn hcomplete hmodels

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_quotient_models_of_not_round
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi)
      (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
      (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
      IsSolutionOn ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) Neck.ancientTimeInterval ∧
      (∃ f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f ∧
        ((∃ d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (Metric.Cylinder.cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S Neck.ancientTimeInterval eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = Neck.SpatialNeck.spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (Neck.SpatialNeck.spatialNeckBuffer eps : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : Neck.SpatialNeck.spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : Convergence.MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
      hlimit⟩ :=
    exists_poleEndpoint_cylindrical_flow_limit_of_not_round F hF hnotround p tau htau hescape
  have hphi := hlimit.1
  have hRP := hlimit.2.1
  have hR := hlimit.2.2.1
  have hconn := hlimit.2.2.2.1
  have hcomplete := hlimit.2.2.2.2.1
  have hsolution := hlimit.2.2.2.2.2.1
  have hf := hlimit.2.2.2.2.2.2.1
  have hscalar := hlimit.2.2.2.2.2.2.2.1
  have hG := hlimit.2.2.2.2.2.2.2.2.1
  have hflow := hlimit.2.2.2.2.2.2.2.2.2.1
  have hcomparison := hlimit.2.2.2.2.2.2.2.2.2.2.1
  have hback := hlimit.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Psi, hPsi, C, hC, href⟩ := hlimit.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨f, hpotential⟩ := hf
  have hsol := hpotential.1
  have hnormal := hpotential.2.1
  have hmass := hpotential.2.2.1
  have hmasslt := hpotential.2.2.2.1
  have hnoncompact := hpotential.2.2.2.2.1
  have hmodels := hpotential.2.2.2.2.2.1
  have hcases := hpotential.2.2.2.2.2.2
  have hmapeq (i : ℕ) : Psi.map i = Phi.map (co.φ i) := by
    funext y
    exact congrArg (fun e => e y) (hPsi i)
  have hbackPsi : ∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
        (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
        (Psi.map i) K (Icc (1 : ℝ) 3) order eps) := by
    intro K hK order eps heps
    simpa only [hmapeq] using hback K hK order eps heps
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    hphi, hRP, hR, hconn, hcomplete, hsolution,
    ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩,
    hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩
  rcases hcases with ⟨d, hd, hf⟩ | hantipodal | hdiagonal
  · have hn := backwardCylinderLimit_eventually_strongNeck_with_map F tau htau q Psi C hC
      co.gInf rfl hbackPsi d hd
    dsimp only at hn
    obtain ⟨hmark, hmap, hnecks⟩ := hn
    refine Or.inl ⟨d, hd, hf, hmark, hmap, ?_, ?_⟩
    · intro y
      exact hf (y.1, y.2 + (d.symm P.basepoint).2)
    · intro eps heps hsmall
      filter_upwards [hnecks eps heps hsmall] with i hi
      obtain ⟨nk, hsource, htarget, hcenter, hnk, hcentral⟩ := hi
      refine ⟨nk, hsource, ?_, hcenter, ?_, ?_⟩
      · apply htarget.trans
        apply image_congr
        intro y _hy
        exact congrFun (hmapeq i) (((Metric.Cylinder.cylinderLineTranslation (d.symm P.basepoint).2).trans d) y)
      · intro y
        exact (hnk y).trans (congrFun (hmapeq i)
          (((Metric.Cylinder.cylinderLineTranslation (d.symm P.basepoint).2).trans d) y.val))
      · apply hcentral.trans
        apply image_congr
        intro y _hy
        exact congrFun (hmapeq i) (((Metric.Cylinder.cylinderLineTranslation (d.symm P.basepoint).2).trans d) y)
  · exact Or.inr (Or.inl hantipodal)
  · exact Or.inr (Or.inr hdiagonal)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_quotient_tube_chains_of_not_round
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi)
      (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
      (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
      IsSolutionOn ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) Neck.ancientTimeInterval ∧
      (∃ f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f ∧
        ((∃ d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (Metric.Cylinder.cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S Neck.ancientTimeInterval eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = Neck.SpatialNeck.spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (Neck.SpatialNeck.spatialNeckBuffer eps : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : Neck.SpatialNeck.spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x) ∧
      ∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
        ∀ L R : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L → L < R → R - L < (2 * alpha)⁻¹ →
        ∃ nk : StrongNeck (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S
            (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
            (fun i => tau (i + N)) (fun i => q (i + N)) hsigma).D (Neck.neckModelTolerance alpha)
            (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (y, L))) 0,
          nk.map.source = univ ×ˢ Ioi (-L) ∧
          (∀ z : Neck.Cylinder, nk.map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          ∀ᶠ i in atTop, ∃ ns : StrongNeck F.S Neck.ancientTimeInterval (2 * alpha)
              (Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (y, L)))) (-tau (phi (co.φ i) + N)),
            ns.map = nk.map.trans (Phi.partialDiffeomorph (co.φ i)) ∧
            univ ×ˢ Icc (0 : ℝ) (R - L) ⊆ ns.map.source ∧
            ∃ chain : OrderedNeckChain F.S Neck.ancientTimeInterval (2 * alpha) (-tau (phi (co.φ i) + N))
                (Phi.map (co.φ i) '' (d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)))),
              chain.count = 1 ∧ ∀ j, chain.centers j = Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (y, L))) ∧
                (chain.necks j).map = ns.map ∧
                chain.lo j = 0 ∧ chain.hi j = R - L))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : Convergence.MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, hdata⟩ :=
    exists_poleEndpoint_strongNecks_or_quotient_models_of_not_round F hF hnotround p tau htau hescape
  refine ⟨b, hb, hbmem, ?_⟩
  obtain ⟨q, N, hsigma, hdata⟩ := hdata
  refine ⟨q, N, hsigma, ?_⟩
  obtain ⟨P, phi, Phi, hdata⟩ := hdata
  refine ⟨P, phi, Phi, ?_⟩
  obtain ⟨R, bf, hsrc, htgt, co, hdata⟩ := hdata
  refine ⟨R, bf, hsrc, htgt, co, ?_⟩
  obtain ⟨hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hrest⟩ := hdata
  refine ⟨hphi, hRP, hR, hconn, hcomplete, hsolution, ?_, hrest⟩
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, hcases⟩ := hf
  refine ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩
  rcases hcases with hunquotiented | hantipodal | ⟨d, hd, hf⟩
  · exact Or.inl hunquotiented
  · exact Or.inr (Or.inl hantipodal)
  · refine Or.inr (Or.inr ⟨d, hd, hf, ?_⟩)
    obtain ⟨hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩ := hrest
    have hmapeq (i : ℕ) : Psi.map i = Phi.map (co.φ i) := by
      funext y
      exact congrArg (fun e => e y) (hPsi i)
    have hcompPsi : ∀ K : Set P.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
        ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) + (tau (phi (co.φ i) + N) + b) * s)))
            (Psi.map i) K (Icc (-A) 0) order delta) := by
      intro K hK A hA order delta hdelta
      simpa only [hmapeq] using
        hcomparison (-A) 0 (neg_nonpos.mpr hA.le) le_rfl K hK order delta hdelta
    intro alpha ha hsmall y L R hL hLR hwidth
    have hh := exists_diagonal_tube_chain_of_backward_comparisons F tau htau q Psi
      (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S hsolution d hd b
      (fun i => hsigma (phi (co.φ i))) hcompPsi ha hsmall y L R hL hLR hwidth
    obtain ⟨nk, hsource, hmap, hchains⟩ := hh
    refine ⟨nk, hsource, hmap, ?_⟩
    filter_upwards [hchains] with i hi
    have hm := hmapeq i
    rw [hm] at hi
    obtain ⟨ns, hns, hinside, chain, hcount, hchain⟩ := hi
    refine ⟨ns, ?_, hinside, chain, hcount, hchain⟩
    exact hns.trans (congrArg (fun e => nk.map.trans e) (hPsi i))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

section
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.SphereSeparation
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_poleEndpoint_strongNecks_or_diagonal_canonical_with_projective_presentation_of_not_round
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (b : ℝ) (_ : b < 0) (hbmem : b ∈ Neck.ancientTimeInterval.carrier)
      (q : ℕ → F.M) (N : ℕ) (hsigma : ∀ i, 0 < tau (i + N) + b)
      (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (phi : ℕ → ℕ)
      (Phi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
        (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
          (fun i => tau (i + N)) (fun i => q (i + N)) hsigma) P phi)
      (R : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M) (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi)
      (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi)
      (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc),
      StrictMono phi ∧ R = P.metric ∧ RiemannianMetricComplete R ∧ ConnectedSpace P.M ∧
      (∀ s : ℝ, s ≤ 0 →
        MetricComplete ({ P with metric := co.gInf s } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
      IsSolutionOn ({ metric := co.gInf } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)) Neck.ancientTimeInterval ∧
      (∃ f : C^∞⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, P.M; ℝ⟯, gradientRicciSoliton (co.gInf 0) f 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f ∧
        normalizedShrinkerMass (co.gInf 0) f = asymptoticReducedVolume F.S b p ∧
        normalizedShrinkerMass (co.gInf 0) f < 1 ∧
        NoncompactSpace P.M ∧
        NoncompactShrinkerIsometryModels
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (co.gInf 0) f ∧
        ((∃ d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d =
        Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d x) = 1 + x.2 ^ 2 / 4) ∧
      let z := d.symm P.basepoint
      let e := (Metric.Cylinder.cylinderLineTranslation z.2).trans d
      e (z.1, 0) = P.basepoint ∧
        (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, e y = d (y.1, y.2 + z.2)) ∧
        (∀ y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (e y) = 1 + (y.2 + z.2) ^ 2 / 4) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 / 11 → ∀ᶠ i in atTop,
          ∃ nk : StrongNeck F.S Neck.ancientTimeInterval eps (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
            nk.map.source = Neck.SpatialNeck.spatialNeckBuffer eps ∧
            nk.map.target = (Phi.map (co.φ i) ∘ e) '' (Neck.SpatialNeck.spatialNeckBuffer eps : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) ∧
            nk.center = z.1 ∧
            (∀ y : Neck.SpatialNeck.spatialNeckBuffer eps, nk.map y.val = Phi.map (co.φ i) (e (y : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder))) ∧
            nk.map '' (univ ×ˢ ({0} : Set ℝ)) =
              (Phi.map (co.φ i) ∘ e) '' (univ ×ˢ ({0} : Set ℝ))) ∨
    (∃ d : (DifferentialGeometry.RealProjectivePlane × ℝ) ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t)
          (cylinderAntipodalQuotientDiffeomorph.trans d)) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderAntipodalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderAntipodalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      ∀ x : DifferentialGeometry.RealProjectivePlane × ℝ, f (d x) = 1 + x.2 ^ 2 / 4) ∨
    (∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ P.M,
      (∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (co.gInf t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
          DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) ∧
      (∀ x : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient,
        f (d x) = cylinderDiagonalQuotientPotential x) ∧
      (∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 → ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
        ∀ L R : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L → L < R → R - L < (2 * alpha)⁻¹ →
        ∃ nk : StrongNeck (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S
            (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
            (fun i => tau (i + N)) (fun i => q (i + N)) hsigma).D (Neck.neckModelTolerance alpha)
            (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (y, L))) 0,
          nk.map.source = univ ×ˢ Ioi (-L) ∧
          (∀ z : Neck.Cylinder, nk.map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
          ∀ᶠ i in atTop, ∃ ns : StrongNeck F.S Neck.ancientTimeInterval (2 * alpha)
              (Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (y, L)))) (-tau (phi (co.φ i) + N)),
            ns.map = nk.map.trans (Phi.partialDiffeomorph (co.φ i)) ∧
            univ ×ˢ Icc (0 : ℝ) (R - L) ⊆ ns.map.source ∧
            ∃ chain : OrderedNeckChain F.S Neck.ancientTimeInterval (2 * alpha) (-tau (phi (co.φ i) + N))
                (Phi.map (co.φ i) '' (d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L R)))),
              chain.count = 1 ∧ ∀ j, chain.centers j = Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (y, L))) ∧
                (chain.necks j).map = ns.map ∧
                chain.lo j = 0 ∧ chain.hi j = R - L) ∧
      (∀ alpha : ℝ, 0 < alpha → 2 * alpha < 1 / 11 →
        ∃ p : Neck.Cylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) = P.basepoint ∧
      ∃ L r C rsource Csource : ℝ, (Neck.neckModelTolerance alpha)⁻¹ < L ∧ |p.2| < L ∧ 1 ≤ r ∧ 1 ≤ C ∧ 1 < rsource ∧ rsource ≤ max r 2 ∧ 1 ≤ Csource ∧
        let U := d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-(L + 1)) (L + 1)))
        ∃ cap : LocalCap (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S
            (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
            (fun i => tau (i + N)) (fun i => q (i + N)) hsigma).D (Neck.neckModelTolerance alpha) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0 U,
          cap.core.carrier = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc (-L) L)) ∧
          cap.tube = d '' (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap '' (univ ×ˢ Icc L (L + 1))) ∧
          (∀ z : Neck.Cylinder, cap.tubeMap z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))) ∧
          cap.chain.count = 1 ∧
          (∀ j, cap.chain.centers j = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L)) ∧
            (∀ z : Neck.Cylinder, (cap.chain.necks j).map z = d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L))) ∧
            cap.chain.lo j = 0 ∧ cap.chain.hi j = 1) ∧
          (∀ y ∈ cap.tube, 40000 < Neck.metricDistance ((co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S.metric 0) P.basepoint y) ∧
          (∃ K : CanonicalWitness (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S
            (poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem
            (fun i => tau (i + N)) (fun i => q (i + N)) hsigma).D (Neck.neckModelTolerance alpha) r C (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) 0,
            K.domain.carrier = U ∧ K.radius = r ∧
            ∃ cap' depth, K.alternative = CanonicalAlternative.cap cap' depth ∧ HEq cap' cap) ∧
          Tendsto (fun i => (tau (phi (co.φ i) + N) + b) * F.S.scalar (-tau (phi (co.φ i) + N)) (q (phi (co.φ i) + N))) atTop (𝓝 1) ∧
          ∃ B : Set P.M, IsCompact B ∧ U ⊆ interior B ∧
            ∀ᶠ i in atTop, B ⊆ Phi.source (co.φ i) ∧
              ∃ cap' : LocalCap F.S Neck.ancientTimeInterval (2 * alpha) (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)) (Phi.map (co.φ i) '' U),
                cap'.core.carrier = Phi.map (co.φ i) '' cap.core.carrier ∧
                cap'.tube = Phi.map (co.φ i) '' cap.tube ∧
                cap'.tubeMap = cap.tubeMap.trans (Phi.partialDiffeomorph (co.φ i)) ∧
                cap'.chain.count = 1 ∧
                (∀ j, cap'.chain.centers j = Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (p.1, L))) ∧
                  (∀ z : Neck.Cylinder, (cap'.chain.necks j).map z = Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, z.2 + L)))) ∧
                  cap'.chain.lo j = 0 ∧ cap'.chain.hi j = 1) ∧
                (∀ y ∈ cap'.tube, 10000 / Real.sqrt (F.S.scalar (-tau (phi (co.φ i) + N)) (q (phi (co.φ i) + N))) ≤
                  Neck.metricDistance (F.S.metric (-tau (phi (co.φ i) + N))) (q (phi (co.φ i) + N)) y) ∧
                ∃ Ks : CanonicalWitness F.S Neck.ancientTimeInterval (2 * alpha) (2 * max r 2) Csource
                    (q (phi (co.φ i) + N)) (-tau (phi (co.φ i) + N)),
                  Ks.domain.carrier = Phi.map (co.φ i) '' U ∧
                  Ks.radius = Real.sqrt (tau (phi (co.φ i) + N) + b) * rsource ∧
                  (∃ cap'' depth, Ks.alternative = CanonicalAlternative.cap cap'' depth ∧ HEq cap'' cap') ∧
                  IsConnected (Phi.map (co.φ i) '' U)ᶜ ∧ IsCompact (closure (Phi.map (co.φ i) '' U)ᶜ) ∧
                  Nonempty (SmoothSideClosure (Phi.map (co.φ i) '' U)ᶜ (frontier (Phi.map (co.φ i) '' U))) ∧
                  range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) =
                    frontier (Phi.map (co.φ i) '' U) ∧
                  Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞
                    (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z, L + 1)))) ∧
                  ∃ G : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ThreeSpace F.M ∞,
                    Metric.closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
                    G '' Metric.ball (0 : ThreeSpace) 1 = (Phi.map (co.φ i) '' U)ᶜ ∧
                    G '' Metric.closedBall (0 : ThreeSpace) 1 = closure (Phi.map (co.φ i) '' U)ᶜ ∧
                    G '' Metric.sphere (0 : ThreeSpace) 1 = frontier (Phi.map (co.φ i) '' U) ∧
                    ∃ e : RealProjectiveThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ F.M,
                      (∀ z : Neck.Cylinder, z ∈ univ ×ˢ Icc (-(L + 1)) (L + 1) →
                        e (Geometry.cylinderDiagonalQuotientDiffeomorph (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z)).val =
                          Phi.map (co.φ i) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap z))) ∧
                      (∀ z : Neck.Cylinder, z.2 ∈ Icc (0 : ℝ) 1 →
                        e (Geometry.cylinderDiagonalQuotientDiffeomorph
                          (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap (z.1, L + z.2))).val = cap'.tubeMap z) ∧
                      ∃ pr : DifferentialGeometry.Topology.ThreeManifold.ProjectivePresentation F.M,
                        (∀ a : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 3, pr.quotient a = e (realProjectiveSpaceQuotientMap a)) ∧
                        ∃ D : ThreeSpace ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ ThreeSpace,
                          D '' Metric.closedBall (0 : ThreeSpace) 1 = Metric.closedBall (0 : ThreeSpace) 1 ∧
                          (∀ z ∈ Metric.closedBall (0 : ThreeSpace) 1,
                            e (realProjectiveThreeAffineBallMap (L + 1) z) = G (D z)))))) ∧
      (∀ y : P.M, 0 < metricScalarAt (co.gInf 0) y) ∧
      IsAncientKappaSolution kappa (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl) ∧
      (∀ t : ℝ, t ≤ 0 → ∀ x : P.M, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        (co.gInf t).inner x v w = (co.gInf 0).inner x v w -
          2 * t * ricciTensor (co.gInf 0) x v w) ∧
      (∀ a c : ℝ, a ≤ c → c ≤ 0 → ∀ K : Set P.M, IsCompact K →
        ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
          Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn co.gInf
            (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
              (inv_pos.mpr (hsigma (phi (co.φ i))))
              (F.S.metric (-tau (phi (co.φ i) + N) +
                (tau (phi (co.φ i) + N) + b) * s)))
            (Phi.map (co.φ i)) K (Icc a c) order eps)) ∧
      (∀ K : Set P.M, IsCompact K → ∀ order : ℕ, ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun theta => co.gInf (1 - theta))
          (backwardScaledMetric F.S (tau (phi (co.φ i) + N)) (htau (phi (co.φ i) + N)))
          (Phi.map (co.φ i)) K (Icc (1 : ℝ) 3) order eps)) ∧
      ∃ Psi : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q)
          ({ P with metric := co.gInf 0 } : PointedRiemannianManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (fun i => phi (co.φ i) + N),
        (∀ i, Psi.partialDiffeomorph i = Phi.partialDiffeomorph (co.φ i)) ∧
        ∃ C : Convergence.MetricConvergenceData Psi,
          (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Psi i) ∧
          (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) := by
  obtain ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
      hphi, hRP, hR, hconn, hcomplete, hsolution, hf, hscalar, hG, hflow, hcomparison, hback,
      Psi, hPsi, C, hC, href⟩ :=
    exists_poleEndpoint_strongNecks_or_quotient_tube_chains_of_not_round F hF hnotround p tau htau hescape
  obtain ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, hcases⟩ := hf
  let _ : ConnectedSpace P.M := hconn
  let Q : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel := { P with metric := co.gInf 0 }
  let PsiDirect : Convergence.PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) Q
      (fun i => phi (co.φ i) + N) := {
    partialDiffeomorph i := Phi.partialDiffeomorph (co.φ i)
    source_exhausts := (Phi.compSubseq co.φ co.strictMono).source_exhausts
    base_mem i := Phi.base_mem (co.φ i)
    basepoint_map i := Phi.basepoint_map (co.φ i) }
  have hcompDirect : ∀ K : Set Q.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ delta : ℝ, 0 < delta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S.metric
          (fun s => scaleMetric (tau (phi (co.φ i) + N) + b)⁻¹
            (inv_pos.mpr (hsigma (phi (co.φ i))))
            (F.S.metric (-tau (phi (co.φ i) + N) + (tau (phi (co.φ i) + N) + b) * s)))
          (PsiDirect.map i) K (Icc (-A) 0) order delta) := by
    intro K hK A hA order delta hdelta
    exact hcomparison (-A) 0 (neg_nonpos.mpr hA.le) le_rfl K hK order delta hdelta
  refine ⟨b, hb, hbmem, q, N, hsigma, P, phi, Phi, R, bf, hsrc, htgt, co,
    hphi, hRP, hR, hconn, hcomplete, hsolution,
    ?_,
    hscalar, hG, hflow, hcomparison, hback, Psi, hPsi, C, hC, href⟩
  refine ⟨f, hsol, hnormal, hmass, hmasslt, hnoncompact, hmodels, ?_⟩
  rcases hcases with hunquotiented | hantipodal | ⟨d, hd, hf, htubes⟩
  · exact Or.inl hunquotiented
  · exact Or.inr (Or.inl hantipodal)
  · refine Or.inr (Or.inr ?_)
    refine ⟨d, hd, hf, htubes, ?_⟩
    intro alpha ha hsmall
    exact exists_diagonal_basepoint_canonical_transport_with_projective_presentation F hF tau htau q PsiDirect
      (co.pointedFlow (htgt := htgt) Phi rfl Subset.rfl).S hsolution ⟨hcomplete 0 le_rfl⟩ d hd b
      (fun i => hsigma (phi (co.φ i))) hcompDirect ha hsmall

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end

section

open DifferentialGeometry.Topology.Manifold.Background

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem nonempty_diffeomorph_sphere_of_one_half_lt_asymptoticReducedVolume
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (b : ℝ) (hb : b < 0) (p : F.M)
    (hmass : (1 / 2 : ℝ≥0∞) < asymptoticReducedVolume F.S b p) :
    Nonempty (DifferentialGeometry.Topology.SphereThree ≃ₘ⟮(𝓡 3), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ F.M) := by
  let : ConnectedSpace F.M := hF.connected
  obtain ⟨⟨q, hq, hsurj, hd⟩, _⟩ := exists_spherical_cover_of_compact_ancientKappa F hF
  obtain ⟨x, hx⟩ := hsurj p
  have hinj : Function.Injective q :=
    covering_injective_of_one_half_lt_asymptoticReducedVolume F.S F.isSolution q hd hq
      b (fun t ht => by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, Set.mem_Iio] using ht.trans_lt hb)
      (fun t ht y => ancientKappa_scalar_nonneg F hF (ht.trans hb.le) y) x
      (by simpa only [hx] using hmass)
  exact ⟨hd.diffeomorphOfBijective ⟨hinj, hsurj⟩⟩

theorem nonempty_diffeomorph_sphere_of_compact_ordinary_cylinder
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (b : ℝ) (hb : b < 0) (p : F.M)
    (P : PointedRiemannianManifold (𝓡 3)) (g : SmoothRiemannianMetric (𝓡 3) P.M)
    (f : C^∞⟮(𝓡 3), P.M; ℝ⟯)
    (d : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, (𝓡 3)⟯ P.M)
    (hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g d = Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num))
    (hpotential : ∀ z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, f (d z) = 1 + z.2 ^ 2 / 4)
    (hmass : normalizedShrinkerMass g f = asymptoticReducedVolume F.S b p) :
    Nonempty (DifferentialGeometry.Topology.SphereThree ≃ₘ⟮(𝓡 3), DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ F.M) := by
  exact nonempty_diffeomorph_sphere_of_one_half_lt_asymptoticReducedVolume F hF b hb p
    (one_half_lt_asymptoticReducedVolume_of_ordinary_cylinder F.S b p P g f d
      hmetric hpotential hmass)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

section
set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold.Background

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem nonempty_antipodal_projectivePlane_diffeomorph :
    Nonempty (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient ≃ₘ⟮𝓡 2, 𝓡 2⟯ RealProjectivePlane) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨e, _he⟩ := DifferentialGeometry.Topology.exists_antipodal_quotient_diffeomorph
    realProjectivePlaneQuotientMap
    (realProjectiveSpaceQuotientMap_isLocalDiffeomorph (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
    realProjectivePlaneQuotientMap_surjective (by
      intro x y
      rw [realProjectivePlaneQuotientMap_eq_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · right
          apply Subtype.ext
          change (y : EuclideanSpace ℝ (Fin 3)) = -(x : EuclideanSpace ℝ (Fin 3))
          simpa only [neg_neg] using (congrArg Neg.neg h).symm
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          simp)
  exact ⟨e⟩

theorem nonempty_positiveComponent_of_compact_nonround_ancientKappa
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.ancientTimeInterval) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) [CompactSpace F.M]
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F)
    (orient : TangentOrientationSection F.M) :
    Nonempty (Neck.PositiveComponent (univ : Set F.M)) := by
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau (i : ℕ) : 0 < tau i := by dsimp only [tau]; positivity
  have hescape : Tendsto tau atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨b, hb, _hbmem, q, N, _hsigma, P, phi, Phi, _R, _bf, _hsrc, _htgt, co,
      _hphi, _hRP, _hR, _hconn, _hcomplete, _hsolution, hf, _hscalar, _hancient,
      _hflow, _hcomparison, _hback, Psi, _hPsi, _C, _hC, _href⟩ :=
    exists_poleEndpoint_strongNecks_or_diagonal_canonical_with_projective_presentation_of_not_round
      F hF hnotround F.basepoint tau htau hescape
  obtain ⟨f, -, -, hmass, -, -, -, hcases⟩ := hf
  rcases hcases with ⟨d, hd, hpotential, -⟩ | ⟨d, -, -⟩ | ⟨_d, -, -, -, hcaps⟩
  · obtain ⟨e⟩ := nonempty_diffeomorph_sphere_of_compact_ordinary_cylinder F hF b hb F.basepoint P
      (co.gInf 0) f d (hd 0 le_rfl) hpotential hmass
    exact ⟨Neck.positiveComponentOfDiffeomorphSphereThree e⟩
  · obtain ⟨e⟩ := nonempty_antipodal_projectivePlane_diffeomorph
    exact (pointedLimit_not_antipodalProduct_diffeomorph Psi (fun _ => orient)
      ⟨(e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).trans d⟩).elim
  · obtain ⟨_p, _hp, _L, _r, _Cmodel, _rsource, _Csource, -, -, -, -,
      -, -, -, _cap, -, -, -, -, -, -,
      -, -, _B, -, -, hcapSource⟩ := hcaps (1 / 100 : ℝ) (by norm_num) (by norm_num)
    obtain ⟨i, hi⟩ := hcapSource.exists
    obtain ⟨-, _cap', -, -, -, -, -, -,
      _Ks, -, -, -, -, -, -, -, -,
      _G, -, -, -, -, e, -, -, pr, -, _D, -, -⟩ := hi
    exact ⟨Neck.positiveComponentOfDiffeomorphProjective F.M pr (Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M ∞)⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

end
