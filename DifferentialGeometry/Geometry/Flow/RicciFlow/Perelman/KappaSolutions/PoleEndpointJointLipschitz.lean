module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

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

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_locallyLipschitzOn_poleEndpoint_redLength_chart
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᶠ k in atTop, LocallyLipschitzOn (W ×ˢ Icc a c)
      (fun v : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2) := by
  obtain ⟨C, Dt, hC, hDt, hmodulus⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_add_time_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  filter_upwards [hmodulus] with k hk
  apply DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_edist_bound
    R x hWt hWJ (J := Icc a c)
    (f := fun z : P.M × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
      (Phi.map (co.φ k) z.1) z.2) hC hDt zero_lt_one
  intro y hy w hw s hs t ht hdist
  simpa only [Real.dist_eq] using hk y hy w hw s hs t ht hdist

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.locallyLipschitzOn_poleEndpoint_redLength_limit_chart
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W : Set E} (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    LocallyLipschitzOn (W ×ˢ Icc a c)
      (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) := by
  obtain ⟨C, Dt, hC, hDt, hmodulus⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_add_time_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  have hlim : ∀ y ∈ J, ∀ w ∈ J, ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      riemannianEDistOf R y w < ENNReal.ofReal 1 →
      |ell (y, s) - ell (w, t)| ≤
        C * (riemannianEDistOf R y w).toReal + Dt * |s - t| := by
    intro y hy w hw s hs t ht hdist
    apply le_of_tendsto ((hconv y hy s hs).sub (hconv w hw t ht)).abs
    filter_upwards [hrho.eventually hmodulus] with k hk
    exact hk y hy w hw s hs t ht hdist
  apply DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_edist_bound
    R x hWt hWJ hC hDt zero_lt_one
  intro y hy w hw s hs t ht hdist
  simpa only [Real.dist_eq] using hlim y hy w hw s hs t ht hdist

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
