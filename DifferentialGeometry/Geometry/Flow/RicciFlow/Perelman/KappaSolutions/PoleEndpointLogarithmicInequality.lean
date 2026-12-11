module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.CompactInverse
public import DifferentialGeometry.Topology.MetricSpace.LipschitzComposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointAffineUpperSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMinimizerCapture
public import DifferentialGeometry.Analysis.Convex.CenteredUpperSupport
public import DifferentialGeometry.Analysis.Convex.AffineSemiconcavity
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointLipschitz
public import DifferentialGeometry.Topology.MetricSpace.LipschitzSwap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientPoleEndpointWeakLaplacian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLaplacianIntegrability
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.EventualLocalInequality
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.LocalInequality
public import DifferentialGeometry.Topology.Manifold.CompactChartBall
public import DifferentialGeometry.Analysis.Integration.Lp.CompactBilinearConvergence
public import DifferentialGeometry.Analysis.Integration.Lp.CompactQuadraticConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.WeightedGradientCoefficients
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointSpatialDerivativeLpConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicZeroOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointGradientResidual
public import DifferentialGeometry.Topology.Compactness.ProductInterval

@[expose] public section

noncomputable section

universe u uE uH

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal NNReal

private theorem exists_lipschitzOnWith_comp_near_of_dist_lt_one
    {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    {V : Set X} {x : X} {f : Z → ℝ} {g : X → Z} {B C : ℝ≥0}
    (hV : IsOpen V) (hx : x ∈ V) (hg : LipschitzOnWith B g (closure V))
    (hf : ∀ u ∈ closure V, ∀ v ∈ closure V, dist (g u) (g v) < 1 →
      dist (f (g u)) (f (g v)) ≤ (C : ℝ) * dist (g u) (g v)) :
    ∃ s : Set X, s ∈ 𝓝 x ∧ LipschitzOnWith (C * B) (fun v => f (g v)) s := by
  exact DifferentialGeometry.Topology.exists_lipschitzOnWith_comp_near_of_dist_lt_one
    hV hx hg hf


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_lipschitzOnWith_poleEndpoint_redLength_in_chart
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) (a : P.M) {J : Set P.M} (hJ : IsCompact J)
    (hchart : J ⊆ (chartAt H a).source) {A δ T : ℝ} (hδ : 1 ≤ δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A) :
    ∃ L : ℝ≥0, ∀ᶠ k in atTop, ∀ t ∈ Icc δ T, ∀ y ∈ J, ∃ s : Set E,
      s ∈ 𝓝 (extChartAt I a y) ∧
      LipschitzOnWith L
        (fun v => redLength ((U).term (phi (co.φ k))).S 0 p
          (Phi.map (co.φ k) ((extChartAt I a).symm v)) t) s := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨s, _, z, hz⟩ := (hancient 0).notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric s) z (by norm_num : 0 < 4) _ hz⟩
  let : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let : T3Space P.M := inferInstance
  let : RiemannianBundle (fun x : P.M => TangentSpace I x) := ⟨R.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : P.M => TangentSpace I x) :=
    ⟨R.inner, R.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : MetricSpace P.M := DifferentialGeometry.Geometry.Comparison.HopfRinow.riemMetricSpace (I := I) (M := P.M)
  have hedist (x y : P.M) : edist x y = riemannianEDistOf R x y :=
    IsRiemannianManifold.out (I := I) x y
  have hchartExt : J ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source] using hchart
  have hcoords : IsCompact ((extChartAt I a) '' J) :=
    hJ.image_of_continuousOn ((continuousOn_extChartAt (I := I) a).mono hchartExt)
  have htarget : (extChartAt I a) '' J ⊆ (extChartAt I a).target := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt I a).map_source (hchartExt hy)
  obtain ⟨B, V, hV, hJV, hVt, hVc, hLipInv⟩ :=
    DifferentialGeometry.Geometry.Metric.ChartLipschitz.exists_lipschitzOnWith_extChartAt_symm_near_isCompact a hcoords htarget
  let K : Set P.M := (extChartAt I a).symm '' closure V
  have hK : IsCompact K :=
    hVc.image_of_continuousOn ((continuousOn_extChartAt_symm (I := I) a).mono hVt)
  obtain ⟨C, hC, hdiff⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hK hδ hbase
  refine ⟨⟨C, hC⟩ * B, ?_⟩
  filter_upwards [hdiff] with k hk
  intro t ht y hy
  refine exists_lipschitzOnWith_comp_near_of_dist_lt_one
    (f := fun z : P.M => redLength ((U).term (phi (co.φ k))).S 0 p
      (Phi.map (co.φ k) z) t) (C := ⟨C, hC⟩)
    hV (hJV (mem_image_of_mem _ hy)) hLipInv ?_
  intro u hu v hv hsmall
  have hedsmall : riemannianEDistOf R ((extChartAt I a).symm u)
      ((extChartAt I a).symm v) < ENNReal.ofReal 1 := by
    rw [← hedist, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmall
  have hpoint := hk ((extChartAt I a).symm u) (mem_image_of_mem _ hu)
    ((extChartAt I a).symm v) (mem_image_of_mem _ hv) t ht hedsmall
  rw [← hedist, edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hpoint
  change _ ≤ C * dist ((extChartAt I a).symm u) ((extChartAt I a).symm v)
  simpa only [Real.dist_eq] using hpoint

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter _root_.Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (times : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < times i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem times q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem times q hsigma

namespace HalfLineMetricConvergenceData

open Compactness.Fields.FlowMetricConvergenceData in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_affine_upper_support_on_compact
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) (a : P.M) {J : Set P.M} (hJ : IsCompact J)
    (hchart : J ⊆ (chartAt H a).source) {δ T A : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T,
      ∀ y ∈ J, ∀ w : E, ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧
        ψ 0 = redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) t ∧
        (fun r => redLength ((U).term (phi (co.φ k))).S 0 p
          (Phi.map (co.φ k) ((extChartAt I a).symm (extChartAt I a y + r • w))) t)
          ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧ deriv (deriv ψ) 0 ≤ D * ‖w‖ ^ 2 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨m, hm⟩ := exists_nat_gt T
  have hsub : Icc (1 - T) (-(δ - 1) / 2) ⊆ Icc (-(m : ℝ)) 0 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let coW : Compactness.Fields.FlowMetricConvergenceData Phi R bf hsrc (1 - T) (-(δ - 1) / 2) :=
    Compactness.Fields.FlowMetricConvergenceData.restrict Phi
      (Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow Phi co m) hsub
  have hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (Y).D co.gInf :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.metricSmooth (htgt := htgt) (Φ := Phi) co rfl (fun _ hx => hx)
  obtain ⟨W, _, hcost⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem times q hsigma Phi R hR co kappa hF p hJ
      (zero_lt_one.trans hδ) hbase
  obtain ⟨K, hK, hJK, hcapture⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_compact_eventual_poleEndpoint_minimizer_capture_of_basepoint_bound (htgt := htgt)
      F hcar hreg b hbmem times q hsigma Phi R hR co hcomplete kappa hF p hJ hδ hbase
  obtain ⟨L, hLip⟩ := Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_lipschitzOnWith_poleEndpoint_redLength_in_chart (htgt := htgt)
    F hcar hreg b hbmem times q hsigma Phi R hR co kappa hF p a hJ hchart hδ.le hbase
  exact
    exists_eventually_poleEndpoint_redLength_affine_upper_support_of_geodesic_capture_and_lipschitz
    F hcar hreg b hbmem times q hsigma Phi R bf hsrc hδ coW hG hboundary
    kappa hF p a hJ hchart hK hJK
    (hcost.mono fun _ hk t ht y hy => hk y hy t ht) hcapture L hLip

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter _root_.Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (times : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < times i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem times q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem times q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_in_chart_sub_quadratic
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) (a : P.M) {J : Set P.M} (hJ : IsCompact J)
    (hchart : J ⊆ (chartAt H a).source) {δ T A : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T,
      ∀ (v w : E) (r₀ r₁ : ℝ),
        MapsTo (fun r : ℝ => v + r • w) (Icc r₀ r₁) ((extChartAt I a) '' J) →
        ConcaveOn ℝ (Icc r₀ r₁)
          (fun r => redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) ((extChartAt I a).symm (v + r • w))) t -
            (D * ‖w‖ ^ 2) / 2 * r ^ 2) := by
  suffices hsupport' :
      ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T,
        ∀ y ∈ J, ∀ w : E, ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ 0 ∧
          ψ 0 = redLength ((U).term (phi (co.φ k))).S 0 p (Phi.map (co.φ k) y) t ∧
          (fun r => redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) ((extChartAt I a).symm (extChartAt I a y + r • w))) t)
            ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧ deriv (deriv ψ) 0 ≤ D * ‖w‖ ^ 2 by
    obtain ⟨D₀, hD₀, n₁, hsupport⟩ := hsupport'
    suffices hLip' :
        ∃ L : NNReal, ∀ᶠ k in atTop, ∀ t ∈ Icc δ T, ∀ y ∈ J, ∃ s : Set E,
          s ∈ 𝓝 (extChartAt I a y) ∧
          LipschitzOnWith L
            (fun v => redLength ((U).term (phi (co.φ k))).S 0 p
              (Phi.map (co.φ k) ((extChartAt I a).symm v)) t) s by
      obtain ⟨L, hLip⟩ := hLip'
      obtain ⟨n₂, hLip₂⟩ := eventually_atTop.mp hLip
      refine ⟨D₀, hD₀, max n₁ n₂, ?_⟩
      intro k hk t ht v w r₀ r₁ hline
      have hk₁ : n₁ ≤ k := (le_max_left _ _).trans hk
      have hk₂ : n₂ ≤ k := (le_max_right _ _).trans hk
      let f : E → ℝ := fun z => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) ((extChartAt I a).symm z)) t
      change ConcaveOn ℝ (Icc r₀ r₁) (fun r => f (v + r • w) - (D₀ * ‖w‖ ^ 2) / 2 * r ^ 2)
      apply DifferentialGeometry.Analysis.concaveOn_sub_quadratic_of_centered_upper_support
        (convex_Icc r₀ r₁)
      · intro r hr
        obtain ⟨y, hy, hcoord⟩ := hline hr
        change extChartAt I a y = v + r • w at hcoord
        obtain ⟨s, hs, hfs⟩ := hLip₂ k hk₂ t ht y hy
        rw [hcoord] at hs
        have hfc : ContinuousAt f (v + r • w) := hfs.continuousOn.continuousAt hs
        have hlinear : ContinuousAt (fun s : ℝ => v + s • w) r := by fun_prop
        exact (hfc.comp (f := fun s : ℝ => v + s • w) hlinear).continuousWithinAt
      · intro x hx
        obtain ⟨y, hy, hcoord⟩ := hline (interior_subset hx)
        change extChartAt I a y = v + x • w at hcoord
        have hinv : (extChartAt I a).symm (v + x • w) = y := by
          rw [← hcoord]
          exact (extChartAt I a).left_inv (by simpa only [extChartAt_source] using hchart hy)
        obtain ⟨ψ, hψ, htouch, hupper, hsecond⟩ := hsupport k hk₁ t ht y hy w
        refine ⟨ψ, hψ, ?_, ?_, hsecond⟩
        · simpa only [f, hinv] using htouch
        · filter_upwards [hupper] with r hr
          have hshift : v + (x + r) • w = (v + x • w) + r • w := by
            rw [add_smul, add_assoc]
          simpa only [f, hcoord, hshift] using hr
    exact Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_lipschitzOnWith_poleEndpoint_redLength_in_chart (htgt := htgt)
      F hcar hreg b hbmem times q hsigma Phi R hR co kappa hF p a hJ hchart hδ.le hbase
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_affine_upper_support_on_compact
    F hcar hreg b hbmem times q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p a hJ hchart (T := T) hδ hbase

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter _root_.Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (times : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < times i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem times q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem times q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_on_convex_chart_subset_sub_norm_sq
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) (a : P.M) {J : Set P.M} (hJ : IsCompact J)
    (hchart : J ⊆ (chartAt H a).source) {δ T A : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T,
      ∀ K : Set E, Convex ℝ K → K ⊆ (extChartAt I a) '' J →
        ConcaveOn ℝ K
          (fun z => redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) ((extChartAt I a).symm z)) t - D / 2 * ‖z‖ ^ 2) := by
  obtain ⟨D₀, hD₀, n, hline⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_in_chart_sub_quadratic
      F hcar hreg b hbmem times q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
      kappa hF p a hJ hchart (T := T) hδ hbase
  refine ⟨D₀, hD₀, n, ?_⟩
  intro k hk t ht K hK hKJ
  apply DifferentialGeometry.Analysis.concaveOn_sub_norm_sq_of_concaveOn_affine_segments hK
  intro x hx y hy
  apply hline k hk t ht x (y - x) 0 1
  intro r hr
  apply hKJ
  simpa only [AffineMap.lineMap_apply_module', add_comm] using hK.lineMap_mem hx hy hr

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter _root_.Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (times : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < times i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem times q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem times q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_locallyLipschitzOn_concaveOn_poleEndpoint_redLength_chart
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) (a : P.M) {J : Set P.M} (hJ : IsCompact J)
    (hchart : J ⊆ (chartAt H a).source) {δ T A : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    {W : Set E} (hWconv : Convex ℝ W) (hWJ : W ⊆ (extChartAt I a) '' J)
    {S : Set ℝ} (hST : S ⊆ Icc δ T) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, ∀ᶠ k in atTop,
      let f : ℝ × E → ℝ := fun z => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I a).symm z.2)) z.1
      LocallyLipschitzOn (S ×ˢ W) f ∧
        ∀ t ∈ S, ConcaveOn ℝ W (fun z => f (t, z) - B z z / 2) := by
  have hWt : W ⊆ (extChartAt I a).target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hWJ hz
    exact (extChartAt I a).map_source (by simpa only [extChartAt_source] using hchart hy)
  have hWInv : MapsTo (extChartAt I a).symm W J := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hWJ hz
    rw [(extChartAt I a).left_inv (by simpa only [extChartAt_source] using hchart hy)]
    exact hy
  obtain ⟨D₀, _, n, hconcave⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_on_convex_chart_subset_sub_norm_sq
      F hcar hreg b hbmem times q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
      kappa hF p a hJ hchart (T := T) hδ hbase
  let B : E →L[ℝ] E →L[ℝ] ℝ := D₀ • innerSL ℝ
  have hB (z : E) : B z z = D₀ * ‖z‖ ^ 2 := by
    change D₀ * inner ℝ z z = D₀ * ‖z‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  refine ⟨B, ?_⟩
  have hLip := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_locallyLipschitzOn_poleEndpoint_redLength_chart (htgt := htgt)
    F hcar hreg b hbmem times q hsigma Phi R hR co kappa hF p hJ (c := T) hδ.le hbase a hWt hWInv
  filter_upwards [hrho.eventually hLip, hrho.eventually (eventually_ge_atTop n)] with k hk hn
  dsimp only
  constructor
  · exact hk.comp_swap.mono (Set.prod_mono hST Subset.rfl)
  · intro t ht
    apply (hconcave (rho k) hn t (hST ht) W hWconv hWJ).congr
    intro z _
    change _ - D₀ / 2 * ‖z‖ ^ 2 = _ - B z z / 2
    erw [hB]
    ring

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Calculus
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_exists_nhds_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (hb : b < 0) {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (kappaSeq : ℕ → ℝ) (hseq : ∀ i, IsAncientKappaSolution (kappaSeq i) ((U).term i))
    (p0 : F.M) (a : P.M) {K : Set P.M} (hK : IsCompact K)
    (hchart : K ⊆ (chartAt H a).source) {δ T A0 : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p0 (q (phi (co.φ k))) 1 ≤ A0)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W)
    (hWK : W ⊆ (extChartAt I a) '' K)
    {S : Set ℝ} (hS : IsOpen S) (hST : S ⊆ Icc δ T)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ᶠ k in atTop,
      let metric : ℝ → SmoothRiemannianMetric I P.M :=
        fun s => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - s)
      let ell : ℝ → P.M → ℝ := fun s y =>
        redLength ((U).term (phi (co.φ (rho k)))).S 0 p0 (Phi.map (co.φ (rho k)) y) s
      let f : ℝ × E → ℝ := fun p => scalarOnE (I := I) a (ell p.1) p.2
      let B : ℝ × E → ℝ := fun p => chartDensityOnE (metric p.1) a p.2 *
        ((1 / 2 : ℝ) * normGradSqFun (metric p.1) (ell p.1) ((extChartAt I a).symm p.2) -
          (1 / 2 : ℝ) * ((U).term (phi (co.φ (rho k)))).S.scalar (-p.1)
            (Phi.map (co.φ (rho k)) ((extChartAt I a).symm p.2)) +
          ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1))
      LocallyLipschitzOn (S ×ˢ W) f ∧
      LocallyIntegrableOn B (S ×ˢ W) (volume.prod μ) ∧
      (∀ i j : Fin (Module.finrank ℝ E),
        LocallyIntegrableOn
          (fun p : ℝ × E => chartDensityOnE (metric p.1) a p.2 *
            chartInvGramOnE (metric p.1) a i j p.2 *
              fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E i))
          (S ×ˢ W) (volume.prod μ)) ∧
      ∀ q0 : ℝ × E, q0 ∈ S ×ˢ W →
      ∃ (J' : Set ℝ) (r : ℝ), IsOpen J' ∧ q0.1 ∈ J' ∧ J' ⊆ S ∧
        0 < r ∧ Metric.ball q0.2 r ⊆ W ∧
        ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        tsupport φ ⊆ J' ×ˢ Metric.ball q0.2 r → (∀ p, 0 ≤ φ p) →
        0 ≤ ∫ p, B p * φ p +
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            (chartDensityOnE (metric p.1) a p.2 *
              chartInvGramOnE (metric p.1) a ij.1 ij.2 p.2) *
              fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E ij.1) *
              fderiv ℝ φ p (0, chartModelBasis E ij.2) ∂volume.prod μ := by
  have hWt : W ⊆ (extChartAt I a).target := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hWK hz
    exact (extChartAt I a).map_source (by simpa only [extChartAt_source] using hchart hy)
  have hWInv : MapsTo (extChartAt I a).symm W K := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hWK hz
    rw [(extChartAt I a).left_inv (by simpa only [extChartAt_source] using hchart hy)]
    exact hy
  have hSpos : S ⊆ Ioi 1 := fun s hs => lt_of_lt_of_le hδ (hST hs).1
  have hraw : Tendsto (fun k => co.φ (rho k)) atTop atTop :=
    co.strictMono.tendsto_atTop.comp hrho
  obtain ⟨A, hregular⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_locallyLipschitzOn_concaveOn_poleEndpoint_redLength_chart
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappaSeq hseq p0 a hK hchart hδ hbase rho hrho hWconv hWK hST
  have hlocal :=
    eventually_exists_nhds_integral_poleEndpoint_redLength_chart_laplacian_nonneg_of_ancient
      F hcar hreg b hbmem tau q hsigma Phi R bf hsrc htgt p0 a hb hF hK (μ := μ)
  have hintegrable := eventually_locallyIntegrableOn_poleEndpoint_redLength_chart_laplacian_rhs
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc htgt p0 a hK (μ := μ)
  filter_upwards [hregular, hraw.eventually hlocal, hraw.eventually hintegrable]
    with k hkregular hklocal hkB
  intro metric ell f B
  have hlip : LocallyLipschitzOn (S ×ˢ W) f := by
    simpa only [f, ell, scalarOnE_def] using hkregular.1
  have hconc : ∀ s ∈ S, ConcaveOn ℝ W (fun z => f (s, z) - A z z / 2) := by
    simpa only [f, ell, scalarOnE_def] using hkregular.2
  have hB : LocallyIntegrableOn B (S ×ˢ W) (volume.prod μ) :=
    hkB S W hS hW hSpos hWt hWInv hlip
  refine ⟨hlip, hB, ?_, ?_⟩
  · intro i j
    exact locallyIntegrableOn_poleEndpoint_redLength_chart_laplacian_flux
      F hcar hreg b hbmem tau q hsigma Phi R bf hsrc htgt p0 a (co.φ (rho k))
      hS hW (fun s hs => mem_Ici.mpr (le_of_lt (mem_Ioi.mp (hSpos hs)))) hWt hlip i j
  · exact hklocal S W hS hW hSpos hWt hWInv hlip A hconc hB

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Calculus
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_integrable_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (hb : b < 0) {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (kappaSeq : ℕ → ℝ) (hseq : ∀ i, IsAncientKappaSolution (kappaSeq i) ((U).term i))
    (p0 : F.M) (a : P.M) {δ T A0 : ℝ} (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p0 (q (phi (co.φ k))) 1 ≤ A0)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I a).target)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {test : ℝ × E → ℝ} (htest : ContDiff ℝ 2 test) (htestc : HasCompactSupport test)
    (hsupport : tsupport test ⊆ Ioo δ T ×ˢ W) (htestn : ∀ p, 0 ≤ test p) :
    ∀ᶠ k in atTop,
      let metric : ℝ → SmoothRiemannianMetric I P.M :=
        fun s => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - s)
      let ell : ℝ → P.M → ℝ := fun s y =>
        redLength ((U).term (phi (co.φ (rho k)))).S 0 p0 (Phi.map (co.φ (rho k)) y) s
      let f : ℝ × E → ℝ := fun p => scalarOnE (I := I) a (ell p.1) p.2
      let B : ℝ × E → ℝ := fun p => chartDensityOnE (metric p.1) a p.2 *
        ((1 / 2 : ℝ) * normGradSqFun (metric p.1) (ell p.1) ((extChartAt I a).symm p.2) -
          (1 / 2 : ℝ) * ((U).term (phi (co.φ (rho k)))).S.scalar (-p.1)
            (Phi.map (co.φ (rho k)) ((extChartAt I a).symm p.2)) +
          ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1))
      let Q : ℝ × E → ℝ := fun p => B p * test p +
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            (chartDensityOnE (metric p.1) a p.2 *
              chartInvGramOnE (metric p.1) a ij.1 ij.2 p.2) *
              fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E ij.1) *
              fderiv ℝ test p (0, chartModelBasis E ij.2)
      Integrable Q (volume.prod μ) ∧ 0 ≤ ∫ p, Q p ∂volume.prod μ := by
  let metric : ℕ → ℝ → SmoothRiemannianMetric I P.M :=
    fun k s => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - s)
  let ell : ℕ → ℝ → P.M → ℝ := fun k s y =>
    redLength ((U).term (phi (co.φ (rho k)))).S 0 p0 (Phi.map (co.φ (rho k)) y) s
  let f : ℕ → ℝ × E → ℝ := fun k p => scalarOnE (I := I) a (ell k p.1) p.2
  let B : ℕ → ℝ × E → ℝ := fun k p => chartDensityOnE (metric k p.1) a p.2 *
    ((1 / 2 : ℝ) * normGradSqFun (metric k p.1) (ell k p.1) ((extChartAt I a).symm p.2) -
      (1 / 2 : ℝ) * ((U).term (phi (co.φ (rho k)))).S.scalar (-p.1)
        (Phi.map (co.φ (rho k)) ((extChartAt I a).symm p.2)) +
      ((Module.finrank ℝ E : ℝ) - f k p) / (2 * p.1))
  let A : ℕ → Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ × E → ℝ :=
    fun k ij p => (chartDensityOnE (metric k p.1) a p.2 *
      chartInvGramOnE (metric k p.1) a ij.1 ij.2 p.2) *
      fderiv ℝ (fun z => f k (p.1, z)) p.2 (chartModelBasis E ij.1)
  let v : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) → ℝ × E :=
    fun ij => (0, chartModelBasis E ij.2)
  apply Analysis.eventually_integrable_integral_mul_add_sum_mul_fderiv_nonneg_of_local
    B A v (Ω := Ioo δ T ×ˢ W) ?_ htest htestc hsupport htestn
  intro z hz
  obtain ⟨r, hr, hrW, hK, hKchart, hballK⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_extChartAt_symm_image_closedBall_subset
      a (hW.mem_nhds hz.2) hWt
  let K : Set P.M := (extChartAt I a).symm '' Metric.closedBall z.2 r
  have hchart : K ⊆ (chartAt H a).source := by
    simpa only [extChartAt_source] using hKchart
  have hballW : Metric.ball z.2 r ⊆ W := Metric.ball_subset_closedBall.trans hrW
  refine ⟨Ioo δ T ×ˢ Metric.ball z.2 r, isOpen_Ioo.prod Metric.isOpen_ball,
    ⟨hz.1, Metric.mem_ball_self hr⟩, Set.prod_mono Subset.rfl hballW, ?_⟩
  have hselected := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_exists_nhds_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    hb hF kappaSeq hseq p0 a hK hchart hδ hbase rho hrho
    Metric.isOpen_ball (convex_ball _ _) hballK isOpen_Ioo Ioo_subset_Icc_self
      (S := Ioo δ T) (T := T) (μ := μ)
  filter_upwards [hselected] with k hk
  obtain ⟨_, hB, hA, hlocal⟩ := hk
  intro ψ hψ hψc hψV hψn
  have hAi : ∀ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      LocallyIntegrableOn (A k ij) (Ioo δ T ×ˢ Metric.ball z.2 r) (volume.prod μ) :=
    fun ij => hA ij.1 ij.2
  refine ⟨DifferentialGeometry.Analysis.integrable_mul_add_sum_mul_fderiv
    (B k) (A k) v hB hAi (hψ.of_le (by norm_num)) hψc hψV, ?_⟩
  apply DifferentialGeometry.Analysis.integral_mul_add_sum_mul_fderiv_nonneg_of_local
    (B k) (A k) v hB hAi ?_ hψ hψc hψV hψn
  intro y hy
  obtain ⟨J', r', hJ', hyJ', hJ'S, hr', hball', hineq⟩ := hlocal y hy
  exact ⟨J' ×ˢ Metric.ball y.2 r', hJ'.prod Metric.isOpen_ball,
    ⟨hyJ', Metric.mem_ball_self hr'⟩, Set.prod_mono hJ'S hball', hineq⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
  Compactness.Foundations.PointedFlowData.t2 Compactness.Foundations.PointedFlowData.sigmaCompact

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

local instance instMeasurableSpacePoleEndpointGradientBilinearConvergence : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_redLength_gradient_bilinear
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {a c A : ℝ}
    (ha : 1 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a' c'))
    (v : E × ℝ → E →L[ℝ] ℝ) (hv : ContinuousOn v (K ×ˢ Icc a' c')) :
    let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
      (volume : Measure ℝ)
    let d : ℕ → E × ℝ → E →L[ℝ] ℝ := fun k z =>
      (fderiv ℝ (fun v : E × ℝ => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm v.1)) v.2) z).comp
          (ContinuousLinearMap.inl ℝ E ℝ)
    let d₀ : E × ℝ → E →L[ℝ] ℝ := fun z =>
      (fderiv ℝ (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let B := fun k (z : E × ℝ) =>
      (w z * chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)) •
      chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)
    let B₀ := fun z : E × ℝ =>
      (w z * chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)) •
        chartGradientBilin (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
    (∀ᶠ k in atTop,
      IntegrableOn (fun z => B k z (d k z) (v z)) (K ×ˢ Icc a' c') ν ∧
      IntegrableOn (fun z => B k z (d k z) (d k z)) (K ×ˢ Icc a' c') ν) ∧
    IntegrableOn (fun z => B₀ z (d₀ z) (v z)) (K ×ˢ Icc a' c') ν ∧
    IntegrableOn (fun z => B₀ z (d₀ z) (d₀ z)) (K ×ˢ Icc a' c') ν ∧
    Tendsto (fun k => ∫ z in K ×ˢ Icc a' c', B k z (d k z) (v z) ∂ν) atTop
      (𝓝 (∫ z in K ×ˢ Icc a' c', B₀ z (d₀ z) (v z) ∂ν)) ∧
    Tendsto (fun k => ∫ z in K ×ˢ Icc a' c', B k z (d k z) (d k z) ∂ν) atTop
      (𝓝 (∫ z in K ×ˢ Icc a' c', B₀ z (d₀ z) (d₀ z) ∂ν)) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, y, hy⟩ := (hF 0).notFlat
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric t) y (by norm_num : 0 < 4)
      (((U).term 0).S.rm04 t y) hy⟩
  let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod (volume : Measure ℝ)
  let d : ℕ → E × ℝ → E →L[ℝ] ℝ := fun k z =>
      (fderiv ℝ (fun v : E × ℝ => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm v.1)) v.2) z).comp
          (ContinuousLinearMap.inl ℝ E ℝ)
  let d₀ : E × ℝ → E →L[ℝ] ℝ := fun z =>
      (fderiv ℝ (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
  let B := fun k (z : E × ℝ) =>
      (w z * chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)) •
      chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)
  let B₀ := fun z : E × ℝ =>
      (w z * chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)) •
        chartGradientBilin (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
  let C : Set (E × ℝ) := K ×ˢ Icc a' c'
  let T : Set (ℝ × E) := Icc (1 - c') (1 - a') ×ˢ K
  let r : E × ℝ → ℝ × E := fun z => (1 - z.2, z.1)
  let r' : ℝ × E → E × ℝ := fun z => (z.2, 1 - z.1)
  have hr : Continuous r := (continuous_const.sub continuous_snd).prodMk continuous_fst
  have hr' : Continuous r' := continuous_snd.prodMk (continuous_const.sub continuous_fst)
  have hrC : MapsTo r C T := by
    intro z hz
    exact ⟨⟨sub_le_sub_left hz.2.2 1, sub_le_sub_left hz.2.1 1⟩, hz.1⟩
  have hrT : MapsTo r' T C := by
    intro z hz
    exact ⟨hz.2, ⟨by dsimp [r']; linarith only [hz.1.2],
      by dsimp [r']; linarith only [hz.1.1]⟩⟩
  let w' : ℝ × E → ℝ := fun z => w (r' z)
  have hw' : ContinuousOn w' T := hw.comp hr'.continuousOn hrT
  obtain ⟨n, hn⟩ := exists_nat_ge (c' - 1)
  have hwindow : Icc (1 - c') (1 - a') ⊆ Icc (-(n : ℝ)) 0 := by
    intro t ht
    constructor
    · linarith only [hn, ht.1]
    · linarith only [ha, haa, ht.2]
  let cw := (Compactness.Fields.Open.flowMetricConvergenceDataOfHalfLineWindow Phi R bf hsrc
    co.φ co.strictMono co.gInf n (co.convergenceOn n).convergence).restrict Phi hwindow
  have hcwMetric : cw.gInf = co.gInf := rfl
  have hcwIndex : cw.φ = co.φ := rfl
  have hcarrier : Icc (1 - c') (1 - a') ⊆ (Y).D.carrier := by
    intro t ht
    change t ≤ 0
    linarith only [ha, haa, ht.2]
  have hKT : K ⊆ (extChartAt I x).target := hKW.trans hWt
  have hTcarrier : T ⊆ (Y).D.carrier ×ˢ K := fun _ hz => ⟨hcarrier hz.1, hz.2⟩
  have hB (k : ℕ) : ContinuousOn (B k) C := by
    let Gk : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) (Y).D :=
      (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M)
        (fun t => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) t)).restrict (Y).D
    have hGk (t : ℝ) : Gk.metric t =
        Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) t := rfl
    have hgram := Compactness.Fields.continuousOn_chartGramOp_gSeqExt
      Phi R bf hsrc htgt (co.φ (rho k)) x hKT
    have h := (DifferentialGeometry.Geometry.Metric.Family.continuousOn_chartDensity_smul_chartGradientBilin
      Gk x (fun z hz => by exact hKT hz.2) (hgram.mono hTcarrier) w' hw').comp
        hr.continuousOn hrC
    simp only [hGk, w', r, r', Function.comp_def, sub_sub_cancel, Prod.eta] at h
    exact h
  have hB₀ : ContinuousOn B₀ C := by
    have h := (cw.continuousOn_chartDensity_smul_chartGradientBilin
      Phi R bf hsrc htgt (1 - c') (1 - a') x hKT hK hcarrier w' hw').comp
        hr.continuousOn hrC
    simp only [hcwMetric, w', r, r', Function.comp_def, sub_sub_cancel, Prod.eta] at h
    exact h
  have hBconv : TendstoUniformlyOn B B₀ atTop C := by
    have h := ((cw.tendstoUniformlyOn_chartDensity_smul_chartGradientBilin
      Phi R bf hsrc htgt (1 - c') (1 - a') x hKT hK hcarrier w' hw').comp r).mono hrC
    have hseq := h.seq_tendstoUniformlyOn rho hrho
    simp only [hcwMetric, hcwIndex, w', r, r', Function.comp_def,
      sub_sub_cancel, Prod.eta] at hseq
    exact hseq
  obtain ⟨N, hd, hd₀, hstrong⟩ := Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_tendsto_toLp_fderiv_poleEndpoint_redLength_chart
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hK hKW hWt hWJ haa hcc 2 (by norm_num)
  have hC : IsCompact C := hK.prod isCompact_Icc
  let _ : IsFiniteMeasure (ν.restrict C) := isFiniteMeasure_restrict.mpr hC.measure_ne_top
  have hv₂ : MemLp v 2 (ν.restrict C) :=
    (hv.memLp_top_of_isCompact hC hC.measurableSet).mono_exponent (by simp)
  have hdevent : ∀ᶠ k in atTop, MemLp (d k) 2 (ν.restrict C) := by
    refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hdk : MemLp (d ((k - N) + N)) 2 (ν.restrict C) := hd (k - N)
    rw [Nat.sub_add_cancel hk] at hdk
    exact hdk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hdevent] with k hk
    exact ⟨integrableOn_bilinear_of_continuousOn_of_isCompact hC (B k) (hB k) hk hv₂,
      integrableOn_bilinear_of_continuousOn_of_isCompact hC (B k) (hB k) hk hk⟩
  · exact integrableOn_bilinear_of_continuousOn_of_isCompact hC B₀ hB₀ hd₀ hv₂
  · exact integrableOn_bilinear_of_continuousOn_of_isCompact hC B₀ hB₀ hd₀ hd₀
  · apply (tendsto_add_atTop_iff_nat N).mp
    exact tendsto_setIntegral_bilinear_of_tendstoUniformlyOn_of_isCompact
      (μ := ν) hC (fun k => B (k + N)) B₀
      (fun k => hB (k + N)) hB₀
      (hBconv.seq_tendstoUniformlyOn (fun k => k + N) (tendsto_add_atTop_nat N))
      (fun k => d (k + N)) d₀ v hd hd₀ hv₂ hstrong
  · apply (tendsto_add_atTop_iff_nat N).mp
    exact tendsto_setIntegral_quadratic_of_tendstoUniformlyOn_of_isCompact
      (μ := ν) hC (fun k => B (k + N)) B₀
      (fun k => hB (k + N)) hB₀
      (hBconv.seq_tendstoUniformlyOn (fun k => k + N) (tendsto_add_atTop_nat N))
      (fun k => d (k + N)) d₀ hd hd₀ hstrong

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

local instance instMeasurableSpacePoleEndpointLogarithmicResidualConvergence : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_logarithmic_residual
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {a c A : ℝ}
    (ha : 1 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a' c'))
    (v : E × ℝ → E →L[ℝ] ℝ) (hv : ContinuousOn v (K ×ˢ Icc a' c')) :
    let ν := (modelHaar (E := E)).prod (volume : Measure ℝ)
    let f := fun k (z : E × ℝ) =>
      redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) z.2
    let f₀ := fun z : E × ℝ => ell ((extChartAt I x).symm z.1, z.2)
    let d := fun k z => (fderiv ℝ (f k) z).comp (ContinuousLinearMap.inl ℝ E ℝ)
    let d₀ := fun z => (fderiv ℝ f₀ z).comp (ContinuousLinearMap.inl ℝ E ℝ)
    let r := fun k (z : E × ℝ) =>
      chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)
    let r₀ := fun z : E × ℝ =>
      chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
    let B := fun k (z : E × ℝ) =>
      chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)
    let B₀ := fun z : E × ℝ =>
      chartGradientBilin (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
    let S := fun k (z : E × ℝ) =>
      ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1))
    let S₀ := fun z : E × ℝ =>
      metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1)
    let Q := fun k z => r k z *
      (((1 / 2 : ℝ) * B k z (d k z) (d k z) - (1 / 2 : ℝ) * S k z +
        ((Module.finrank ℝ E : ℝ) - f k z) / (2 * z.2)) * w z +
          B k z (d k z) (v z))
    let Q₀ := fun z => r₀ z *
      (((1 / 2 : ℝ) * B₀ z (d₀ z) (d₀ z) - (1 / 2 : ℝ) * S₀ z +
        ((Module.finrank ℝ E : ℝ) - f₀ z) / (2 * z.2)) * w z +
          B₀ z (d₀ z) (v z))
    (∀ᶠ k in atTop, IntegrableOn (Q k) (K ×ˢ Icc a' c') ν) ∧
      IntegrableOn Q₀ (K ×ˢ Icc a' c') ν ∧
      Tendsto (fun k => ∫ z in K ×ˢ Icc a' c', Q k z ∂ν) atTop
        (𝓝 (∫ z in K ×ˢ Icc a' c', Q₀ z ∂ν)) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, y, hy⟩ := (hF 0).notFlat
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.metric t) y (by norm_num : 0 < 4)
      (((U).term 0).S.rm04 t y) hy⟩
  let ν := (modelHaar (E := E)).prod (volume : Measure ℝ)
  let C := K ×ˢ Icc a' c'
  let f := fun k (z : E × ℝ) =>
    redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) z.2
  let f₀ := fun z : E × ℝ => ell ((extChartAt I x).symm z.1, z.2)
  let d := fun k z => (fderiv ℝ (f k) z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let d₀ := fun z => (fderiv ℝ f₀ z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let r := fun k (z : E × ℝ) =>
    chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
      ((extChartAt I x).symm z.1)
  let r₀ := fun z : E × ℝ =>
    chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
  let B := fun k (z : E × ℝ) =>
    chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
      ((extChartAt I x).symm z.1)
  let B₀ := fun z : E × ℝ =>
    chartGradientBilin (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
  let S := fun k (z : E × ℝ) =>
    ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1))
  let S₀ := fun z : E × ℝ =>
    metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1)
  let e := fun k z => (w z * r k z) * B k z (d k z) (d k z)
  let e₀ := fun z => (w z * r₀ z) * B₀ z (d₀ z) (d₀ z)
  let s := fun k z => w z * r k z * S k z
  let s₀ := fun z => w z * r₀ z * S₀ z
  let z₀ := fun k z => r k z * (w z / (2 * z.2)) *
    ((Module.finrank ℝ E : ℝ) - f k z)
  let zInf := fun z => r₀ z * (w z / (2 * z.2)) *
    ((Module.finrank ℝ E : ℝ) - f₀ z)
  let l := fun k z => r k z * B k z (d k z) (v z)
  let l₀ := fun z => r₀ z * B₀ z (d₀ z) (v z)
  have he := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_redLength_gradient_bilinear
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hK hKW hWt hWJ haa hcc w hw v hv
  have hl := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_redLength_gradient_bilinear
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hK hKW hWt hWJ haa hcc
    (fun _ => 1) continuousOn_const v hv
  have ha' : 1 ≤ a' := (ha.trans haa).le
  have hKt : K ⊆ (extChartAt I x).target := hKW.trans hWt
  have hs := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrableOn_and_tendsto_integral_poleEndpoint_chartDensity_mul_scalar (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R co (c := c') ha' rho hrho x hK hKt w hw
  have htime : ContinuousOn (fun z : E × ℝ => w z / (2 * z.2)) C :=
    hw.div (continuousOn_const.mul continuous_snd.continuousOn) (fun z hz =>
      mul_ne_zero (by norm_num) (ne_of_gt (zero_lt_one.trans_le (ha'.trans hz.2.1))))
  have hz := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_chartDensity_mul_sub_redLength (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ (c := c') ha' hbase
    rho hrho ell
    (fun y hy t ht => hconv y hy t ⟨haa.le.trans ht.1, ht.2.trans hcc.le⟩)
    x hK hKt (fun y hy => hWJ (hKW hy)) (Module.finrank ℝ E : ℝ)
    (fun z => w z / (2 * z.2)) htime
  have heSrc : ∀ᶠ k in atTop, IntegrableOn (e k) C ν := by
    filter_upwards [he.1] with k hk
    simpa only [e, r, B, d, f, smul_apply, smul_eq_mul] using hk.2
  have heInf : IntegrableOn e₀ C ν := by
    simpa only [e₀, r₀, B₀, d₀, f₀, smul_apply, smul_eq_mul] using he.2.2.1
  have heConv : Tendsto (fun k => ∫ z in C, e k z ∂ν) atTop
      (𝓝 (∫ z in C, e₀ z ∂ν)) := by
    simpa only [e, e₀, r, r₀, B, B₀, d, d₀, f, f₀, smul_apply, smul_eq_mul] using he.2.2.2.2
  have hlSrc : ∀ᶠ k in atTop, IntegrableOn (l k) C ν := by
    filter_upwards [hl.1] with k hk
    simpa only [l, r, B, d, f, one_mul, smul_apply, smul_eq_mul] using hk.1
  have hlInf : IntegrableOn l₀ C ν := by
    simpa only [l₀, r₀, B₀, d₀, f₀, one_mul, smul_apply, smul_eq_mul] using hl.2.1
  have hlConv : Tendsto (fun k => ∫ z in C, l k z ∂ν) atTop
      (𝓝 (∫ z in C, l₀ z ∂ν)) := by
    simpa only [l, l₀, r, r₀, B, B₀, d, d₀, f, f₀, one_mul, smul_apply, smul_eq_mul]
      using hl.2.2.2.1
  have hsSrc : ∀ᶠ k in atTop, IntegrableOn (s k) C ν := hs.2.1
  have hsInf : IntegrableOn s₀ C ν := hs.1
  have hsConv : Tendsto (fun k => ∫ z in C, s k z ∂ν) atTop
      (𝓝 (∫ z in C, s₀ z ∂ν)) := hs.2.2
  have hzSrc : ∀ᶠ k in atTop, IntegrableOn (z₀ k) C ν := hz.1
  have hzInf : IntegrableOn zInf C ν := hz.2.1
  have hzConv : Tendsto (fun k => ∫ z in C, z₀ k z ∂ν) atTop
      (𝓝 (∫ z in C, zInf z ∂ν)) := hz.2.2
  let Q := fun k z => (1 / 2 : ℝ) * e k z - (1 / 2 : ℝ) * s k z + z₀ k z + l k z
  let Q₀ := fun z => (1 / 2 : ℝ) * e₀ z - (1 / 2 : ℝ) * s₀ z + zInf z + l₀ z
  have hQSrc : ∀ᶠ k in atTop, IntegrableOn (Q k) C ν := by
    filter_upwards [heSrc, hsSrc, hzSrc, hlSrc] with k hkE hkS hkZ hkL
    exact (((hkE.const_mul (1 / 2 : ℝ)).sub (hkS.const_mul (1 / 2 : ℝ))).add hkZ).add hkL
  have hQInf : IntegrableOn Q₀ C ν :=
    (((heInf.const_mul (1 / 2 : ℝ)).sub (hsInf.const_mul (1 / 2 : ℝ))).add hzInf).add hlInf
  have hQInt (k : ℕ) (hkE : IntegrableOn (e k) C ν) (hkS : IntegrableOn (s k) C ν)
      (hkZ : IntegrableOn (z₀ k) C ν) (hkL : IntegrableOn (l k) C ν) :
      (∫ z in C, Q k z ∂ν) =
        (1 / 2 : ℝ) * (∫ z in C, e k z ∂ν) - (1 / 2 : ℝ) * (∫ z in C, s k z ∂ν) +
          (∫ z in C, z₀ k z ∂ν) + ∫ z in C, l k z ∂ν := by
    dsimp only [Q]
    have hE := hkE.const_mul (1 / 2 : ℝ)
    have hS := hkS.const_mul (1 / 2 : ℝ)
    rw [integral_add
      (f := fun z => (1 / 2 : ℝ) * e k z - (1 / 2 : ℝ) * s k z + z₀ k z)
      (g := l k) ((hE.sub hS).add hkZ) hkL]
    rw [integral_add
      (f := fun z => (1 / 2 : ℝ) * e k z - (1 / 2 : ℝ) * s k z)
      (g := z₀ k) (hE.sub hS) hkZ]
    rw [integral_sub (f := fun z => (1 / 2 : ℝ) * e k z)
      (g := fun z => (1 / 2 : ℝ) * s k z) hE hS,
      integral_const_mul, integral_const_mul]
  have hQInt₀ : (∫ z in C, Q₀ z ∂ν) =
      (1 / 2 : ℝ) * (∫ z in C, e₀ z ∂ν) - (1 / 2 : ℝ) * (∫ z in C, s₀ z ∂ν) +
        (∫ z in C, zInf z ∂ν) + ∫ z in C, l₀ z ∂ν := by
    dsimp only [Q₀]
    have hE := heInf.const_mul (1 / 2 : ℝ)
    have hS := hsInf.const_mul (1 / 2 : ℝ)
    rw [integral_add
      (f := fun z => (1 / 2 : ℝ) * e₀ z - (1 / 2 : ℝ) * s₀ z + zInf z)
      (g := l₀) ((hE.sub hS).add hzInf) hlInf]
    rw [integral_add
      (f := fun z => (1 / 2 : ℝ) * e₀ z - (1 / 2 : ℝ) * s₀ z)
      (g := zInf) (hE.sub hS) hzInf]
    rw [integral_sub (f := fun z => (1 / 2 : ℝ) * e₀ z)
      (g := fun z => (1 / 2 : ℝ) * s₀ z) hE hS,
      integral_const_mul, integral_const_mul]
  have hQConv : Tendsto (fun k => ∫ z in C, Q k z ∂ν) atTop
      (𝓝 (∫ z in C, Q₀ z ∂ν)) := by
    rw [hQInt₀]
    apply ((((tendsto_const_nhds.mul heConv).sub
      (tendsto_const_nhds.mul hsConv)).add hzConv).add hlConv).congr'
    filter_upwards [heSrc, hsSrc, hzSrc, hlSrc] with k hkE hkS hkZ hkL
    exact (hQInt k hkE hkS hkZ hkL).symm
  have hQeq (k : ℕ) : Q k = fun z => r k z *
      (((1 / 2 : ℝ) * B k z (d k z) (d k z) - (1 / 2 : ℝ) * S k z +
        ((Module.finrank ℝ E : ℝ) - f k z) / (2 * z.2)) * w z +
          B k z (d k z) (v z)) := by
    funext z
    dsimp only [Q, e, s, z₀, l]
    simp only [div_eq_mul_inv]
    ring
  have hQeq₀ : Q₀ = fun z => r₀ z *
      (((1 / 2 : ℝ) * B₀ z (d₀ z) (d₀ z) - (1 / 2 : ℝ) * S₀ z +
        ((Module.finrank ℝ E : ℝ) - f₀ z) / (2 * z.2)) * w z +
          B₀ z (d₀ z) (v z)) := by
    funext z
    dsimp only [Q₀, e₀, s₀, zInf, l₀]
    simp only [div_eq_mul_inv]
    ring
  simpa only [hQeq, hQeq₀] using And.intro hQSrc (And.intro hQInf hQConv)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_logarithmic_residual_nonneg_of_source_inequalities
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {a c A : ℝ}
    (ha : 1 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W K : Set E} (hW : IsOpen W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a' c'))
    (v : E × ℝ → E →L[ℝ] ℝ) (hv : ContinuousOn v (K ×ˢ Icc a' c')) :
    let ν := (modelHaar (E := E)).prod (volume : Measure ℝ)
    let f := fun k (z : E × ℝ) =>
      redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) z.2
    let f₀ := fun z : E × ℝ => ell ((extChartAt I x).symm z.1, z.2)
    let d := fun k z => (fderiv ℝ (f k) z).comp (ContinuousLinearMap.inl ℝ E ℝ)
    let d₀ := fun z => (fderiv ℝ f₀ z).comp (ContinuousLinearMap.inl ℝ E ℝ)
    let r := fun k (z : E × ℝ) =>
      chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)
    let r₀ := fun z : E × ℝ =>
      chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
    let B := fun k (z : E × ℝ) =>
      chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1)
    let B₀ := fun z : E × ℝ =>
      chartGradientBilin (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
    let S := fun k (z : E × ℝ) =>
      ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1))
    let S₀ := fun z : E × ℝ =>
      metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1)
    let Q := fun k z => r k z *
      (((1 / 2 : ℝ) * B k z (d k z) (d k z) - (1 / 2 : ℝ) * S k z +
        ((Module.finrank ℝ E : ℝ) - f k z) / (2 * z.2)) * w z +
          B k z (d k z) (v z))
    let Q₀ := fun z => r₀ z *
      (((1 / 2 : ℝ) * B₀ z (d₀ z) (d₀ z) - (1 / 2 : ℝ) * S₀ z +
        ((Module.finrank ℝ E : ℝ) - f₀ z) / (2 * z.2)) * w z +
          B₀ z (d₀ z) (v z))
    (∀ᶠ k in atTop, 0 ≤ ∫ z in K ×ˢ Icc a' c', Q k z ∂ν) →
      IntegrableOn Q₀ (K ×ˢ Icc a' c') ν ∧
        0 ≤ ∫ z in K ×ˢ Icc a' c', Q₀ z ∂ν := by
  dsimp only
  intro hsource
  have h := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_logarithmic_residual
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hK hKW hWt hWJ haa hcc w hw v hv
  exact ⟨h.2.1, ge_of_tendsto h.2.2 hsource⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

local instance instMeasurableSpacePoleEndpointLogarithmicLimit : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_logarithmic_nonneg_of_eventually_nonneg_source_integral
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {a c A : ℝ}
    (ha : 1 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W : Set E} (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    (test : ℝ × E → ℝ) (htest : ContDiff ℝ 2 test)
    (htestc : HasCompactSupport test) (hsupport : tsupport test ⊆ Ioo a c ×ˢ W)
    (hsource :
      let μ := modelHaar (E := E)
      let g := fun k s => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - s)
      let l := fun k y s => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) s
      let r := fun k (z : ℝ × E) =>
        -(1 / 2 : ℝ) * ((U).term (phi (co.φ (rho k)))).S.scalar (-z.1)
          (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.2)) +
          ((Module.finrank ℝ E : ℝ) - l k ((extChartAt I x).symm z.2) z.1) / (2 * z.1)
      ∀ᶠ k in atTop, 0 ≤ ∫ z : ℝ × E,
        chartDensityOnE (g k z.1) x z.2 *
            ((1 / 2 : ℝ) * normGradSqFun (g k z.1) (fun y => l k y z.1)
              ((extChartAt I x).symm z.2) + r k z) * test z +
          (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            (chartDensityOnE (g k z.1) x z.2 *
              chartInvGramOnE (g k z.1) x ij.1 ij.2 z.2) *
              fderiv ℝ (scalarOnE (I := I) x (fun y => l k y z.1)) z.2
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E ij.1) *
              fderiv ℝ test z (0, DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E ij.2))
                ∂volume.prod μ) :
    let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
    let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
    let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
    let density := fun z => chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
    let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
    let Q := fun z => density z *
      (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
        ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * test z +
          B z (d z) (fderiv ℝ (fun y => test (z.1, y)) z.2))
    Integrable Q ((volume : Measure ℝ).prod (modelHaar (E := E))) ∧
      0 ≤ ∫ z, Q z ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
  obtain ⟨a', c', K, haa, hcc, hK, hKW, hsupp⟩ :=
    htestc.exists_subset_closed_interval_prod hsupport
  let w : E × ℝ → ℝ := fun z => test z.swap
  let v : E × ℝ → E →L[ℝ] ℝ := fun z =>
    (fderiv ℝ w z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hwSmooth : ContDiff ℝ 2 w := htest.comp (contDiff_snd.prodMk contDiff_fst)
  have hw : ContinuousOn w (K ×ˢ Icc a' c') := hwSmooth.continuous.continuousOn
  have hv : ContinuousOn v (K ×ˢ Icc a' c') :=
    ((hwSmooth.continuous_fderiv (by norm_num)).clm_comp continuous_const).continuousOn
  have hlim := Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_logarithmic_residual_nonneg_of_source_inequalities
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hK hKW hWt hWJ haa hcc w hw v hv
  have hsourceEq := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_integral_poleEndpoint_redLength_chart_laplacian_eq_gradient (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha.le hbase
    rho hrho x hW hK hKW hWt hWJ haa hcc
  have htarget := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_poleEndpoint_logarithmic_residual_iff_and_integral_eq_joint (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha.le hbase
    rho hrho ell hconv x hW hK hKW hWt hWJ haa hcc test
      (htest.differentiable (by norm_num)) hsupp
  have hselected := hlim (by
    filter_upwards [hsource, hsourceEq] with k hk heq
    rw [heq test (htest.differentiable (by norm_num)) hsupp] at hk
    simpa only [w, v, chartDensityOnE, sub_eq_add_neg, neg_mul, add_assoc,
      Prod.fst_swap, Prod.snd_swap] using hk)
  refine ⟨htarget.1.mpr hselected.1, ?_⟩
  rw [htarget.2]
  exact hselected.2

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end

section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

open Filter Set TopologicalSpace _root_.MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopologicalSpacePoleEndpointLogarithmicInequality : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointLogarithmicInequality : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointLogarithmicInequality : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

local instance instMeasurableSpacePoleEndpointLogarithmicInequality : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_poleEndpoint_logarithmic_nonneg
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (hb : b < 0) {kappa0 : ℝ} (hAncient : IsAncientKappaSolution kappa0 F)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {a c A : ℝ}
    (ha : 1 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W : Set E} (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    (test : ℝ × E → ℝ) (htest : ContDiff ℝ 2 test)
    (htestc : HasCompactSupport test) (hsupport : tsupport test ⊆ Ioo a c ×ˢ W)
    (htestn : ∀ z, 0 ≤ test z) :
    let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
    let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
    let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
    let density := fun z => chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
    let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
    let Q := fun z => density z *
      (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
        ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * test z +
          B z (d z) (fderiv ℝ (fun y => test (z.1, y)) z.2))
    Integrable Q ((volume : Measure ℝ).prod (modelHaar (E := E))) ∧
      0 ≤ ∫ z, Q z ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
  apply Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_logarithmic_nonneg_of_eventually_nonneg_source_integral
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hWt hWJ test htest htestc hsupport
  have hsource := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_integrable_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    (hb := hb) (kappa := kappa0) (hF := hAncient) (kappaSeq := kappa) (hseq := hF)
    (p0 := p) (a := x) (hδ := ha) hbase rho hrho hW hWt
    (μ := modelHaar (E := E)) htest htestc hsupport htestn
  have hscalar_generic (L : P.M → ℝ) (z : E) :
      scalarOnE (I := I) x L z = L ((extChartAt I x).symm z) := rfl
  have hfd_generic (L : P.M → ℝ) :
      fderiv ℝ (fun z : E => scalarOnE (I := I) x L z) =
        fderiv ℝ (fun z : E => L ((extChartAt I x).symm z)) := by
    rfl
  filter_upwards [hsource] with k hk
  simpa only [hscalar_generic, hfd_generic, sub_eq_add_neg, neg_mul, add_assoc] using hk.2

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_poleEndpoint_logarithmic_nonneg_of_isCompact_closure
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (hb : b < 0) {kappa0 : ℝ} (hAncient : IsAncientKappaSolution kappa0 F)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {a c A : ℝ}
    (ha : 1 < a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y : P.M, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W : Set E} (hW : IsOpen W)
    (hWc : IsCompact (closure W))
    (hWt : closure W ⊆ (extChartAt I x).target)
    (test : ℝ × E → ℝ) (htest : ContDiff ℝ 2 test)
    (htestc : HasCompactSupport test) (hsupport : tsupport test ⊆ Ioo a c ×ˢ W)
    (htestn : ∀ z, 0 ≤ test z) :
    let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
    let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
    let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
    let density := fun z => chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
    let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
    let Q := fun z => density z *
      (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
        ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * test z +
          B z (d z) (fderiv ℝ (fun y => test (z.1, y)) z.2))
    Integrable Q ((volume : Measure ℝ).prod (modelHaar (E := E))) ∧
      0 ≤ ∫ z, Q z ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
  let J : Set P.M := (extChartAt I x).symm '' closure W
  have hJ : IsCompact J := hWc.image_of_continuousOn
    ((continuousOn_extChartAt_symm x).mono hWt)
  have hWJ : MapsTo (extChartAt I x).symm W J := fun z hz =>
    mem_image_of_mem _ (subset_closure hz)
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_poleEndpoint_logarithmic_nonneg
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    hb hAncient kappa hF p hJ ha hbase rho hrho ell (fun y _ t ht => hconv y t ht)
    x hW (subset_closure.trans hWt) hWJ test htest htestc hsupport htestn

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality.CheegerGromovCompactness

end
