module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings

public section

noncomputable section

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem metric_zero_le_of_curvatureOperator_nonnegative
    (L : PointedFlowData (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    (hcurv : ∀ s ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      CanonicalNeighborhood.PointedFlowNonnegativeCurvatureOperator L s)
    {s : ℝ} (hs : s ≤ 0) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    ∀ (x : L.M) (v : TangentSpace I x),
      (L.S.metric 0).inner x v v ≤ (L.S.metric s).inner x v v := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : IsManifold I 1 L.M := IsManifold.of_le (n := (∞ : WithTop ℕ∞)) (by decide)
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : T2Space L.M := L.t2
  intro x v
  have hRic : ∀ t ∈ Ioo s 0, ∀ y : L.M, ∀ w : TangentSpace I y,
      0 ≤ L.S.ricciAt t y (vec2 w w) := by
    intro t ht y w
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (L.S.metric t) y).mpr
    intro n c v' w'
    simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
      hcurv t ht.2.le y n c v' w'
  have hanti := Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior L.S L.isSolution
    (a := s) (b := 0) (fun _ ht => ht.2) (fun _ ht => ht.2) hRic x v
  exact hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_zero_le_poleEndpoint_limit_of_ancient
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {kappa : ℝ} (hAncient : IsAncientKappaSolution kappa F)
    {s : ℝ} (hs : s ≤ 0) (x : P.M) (v : TangentSpace I x) :
    (co.gInf 0).inner x v v ≤ (co.gInf s).inner x v v := by
  have hconv := co.metric_convergence (Φ := Phi) (fun _ ht => ht)
  have h0 := hconv 0 (by change (0 : ℝ) ≤ 0; exact le_rfl) x v v
  have htime := hconv s hs x v v
  apply le_of_tendsto_of_tendsto h0 htime
  filter_upwards [] with k
  simp only [Function.comp_apply, Compactness.Foundations.PointedCGHMaps.compSubseq_map]
  exact metric_zero_le_of_curvatureOperator_nonnegative ((Y).term (phi (co.φ k)))
    (fun t ht => poleEndpointRescaledFlowSeq_nonnegativeCurvatureOperator
      F hcar hreg b hbmem tau q hsigma hAncient.nonnegativeCurvatureOperator
        (phi (co.φ k)) ht) hs _ _

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_complete_poleEndpoint_limit_of_ancient
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {kappa : ℝ} (hAncient : IsAncientKappaSolution kappa F)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    {s : ℝ} (hs : s ≤ 0) :
    Compactness.CheegerGromov.Pointed.MetricComplete ({ P with metric := co.gInf s } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I) := by
  apply Compactness.CheegerGromov.Pointed.MetricComplete.complete_of_lower
    ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I)
    hcomplete (co.gInf s) 1 zero_lt_one
  intro x v
  simpa only [one_mul] using Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_zero_le_poleEndpoint_limit_of_ancient
    F hcar hreg b hbmem tau q hsigma Phi R co hAncient hs x v

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_complete_poleEndpoint_limit_time_sub_of_ancient
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {kappa : ℝ} (hAncient : IsAncientKappaSolution kappa F)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    {t : ℝ} (ht : 1 ≤ t) :
    Compactness.CheegerGromov.Pointed.MetricComplete ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I) :=
  Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_complete_poleEndpoint_limit_of_ancient F hcar hreg b hbmem tau q hsigma
    Phi R co hAncient hcomplete (sub_nonpos.mpr ht)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
