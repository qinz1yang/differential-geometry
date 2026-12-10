module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.HalfLineOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMetricMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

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
  Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private theorem poleEndpointRescaledFlowSeq_inner_le_of_ancient
    (i : ℕ) {kappa : ℝ} (hancient : IsAncientKappaSolution kappa ((U).term i))
    {s t : ℝ} (hs : s ≤ 0) (ht : t ≤ 0) (hst : s ≤ t)
    (y : F.M) (w : TangentSpace I y) :
    (((Y).term i).S.metric t).inner y w w ≤
      (((Y).term i).S.metric s).inner y w w := by
  have hanti := IsAncientKappaSolution.metric_inner_antitoneOn ((U).term i) hancient y w
  have hle := hanti (by change s - 1 ≤ 0; exact sub_nonpos.mpr (hs.trans zero_le_one))
    (by change t - 1 ≤ 0; exact sub_nonpos.mpr (ht.trans zero_le_one))
    (sub_le_sub_right hst 1)
  have hshift (r : ℝ) := congrArg (fun g : SmoothRiemannianMetric I F.M => g.inner y w w)
    (poleEndpointRescaledFlowSeq_metric_eq_shift F hcar hreg b hbmem tau q hsigma i r)
  exact (hshift t).le.trans (hle.trans (hshift s).ge)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_inner_antitoneOn_of_poleEndpointRescaledFlowSeq
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (x : P.M) (v : TangentSpace I x) :
    AntitoneOn (fun s : ℝ => (co.gInf s).inner x v v) (Iic 0) := by
  intro s hs t ht hst
  change s ≤ 0 at hs
  change t ≤ 0 at ht
  apply co.inner_le_of_eventually_source_inner_le Phi ht hs
  exact Filter.Eventually.of_forall fun k y w =>
    poleEndpointRescaledFlowSeq_inner_le_of_ancient F hcar hreg b hbmem tau q hsigma
      (phi (co.φ k)) (hancient (phi (co.φ k))) hs ht hst y w

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_inner_le_at_reflected_times
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    {a s : ℝ} (ha : 1 ≤ a) (has : a ≤ s) (x : P.M) (v : TangentSpace I x) :
    (co.gInf (1 - a)).inner x v v ≤ (co.gInf (1 - s)).inner x v v := by
  have hanti := co.metric_inner_antitoneOn_of_poleEndpointRescaledFlowSeq
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient x v
  exact hanti (by change 1 - s ≤ 0; linarith)
    (by change 1 - a ≤ 0; linarith) (sub_le_sub_left has 1)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end
