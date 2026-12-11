module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointHamiltonJacobiLimitAE

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth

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

local instance instMeasurableSpacePoleEndpointHamiltonJacobiTimeChart : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [local instance] covectorNormedAddCommGroup covectorNormedSpace

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_poleEndpoint_redLength_limit_hamilton_jacobi_time_chart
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
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    let ν := (volume : Measure ℝ).prod
      (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E))
    let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
    let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
    ∀ᵐ z ∂ν, z ∈ Ioo a c ×ˢ W →
      deriv (fun t : ℝ => f (t, z.2)) z.1 + (1 / 2 : ℝ) *
        chartGradientBilin (co.gInf (1 - z.1)) x
          ((extChartAt I x).symm z.2) (d z) (d z) -
      (1 / 2 : ℝ) *
        metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2) +
      f z / (2 * z.1) = 0 := by
  let f : E × ℝ → ℝ := fun z => ell ((extChartAt I x).symm z.1, z.2)
  have hEq := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_poleEndpoint_redLength_limit_hamilton_jacobi
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hWt hWJ
  have hDiff := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_differentiableAt_poleEndpoint_redLength_limit_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha.le hbase
    rho hrho ell hconv x hW hWt hWJ
  have hswap := (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ))
    (ν := DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E))).quasiMeasurePreserving
  filter_upwards [hswap.ae hEq, hswap.ae hDiff] with z heq hdiff hzo
  have hzOld : (z.2, z.1) ∈ W ×ˢ Ioo a c := ⟨hzo.2, hzo.1⟩
  have hd : DifferentiableAt ℝ f (z.2, z.1) := hdiff hzOld
  have ht : deriv (fun t : ℝ => ell ((extChartAt I x).symm z.2, t)) z.1 =
      fderiv ℝ f (z.2, z.1) (0, 1) := by
    simpa only [f, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using
      (hd.hasFDerivAt.comp z.1
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.2 z.1)).hasDerivAt.deriv
  have hs : fderiv ℝ (fun y : E => ell ((extChartAt I x).symm y, z.1)) z.2 =
      (fderiv ℝ f (z.2, z.1)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    exact (hd.hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.2 z.1)).fderiv
  change deriv (fun t : ℝ => ell ((extChartAt I x).symm z.2, t)) z.1 +
      (1 / 2 : ℝ) * chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
        (fderiv ℝ (fun y : E => ell ((extChartAt I x).symm y, z.1)) z.2)
        (fderiv ℝ (fun y : E => ell ((extChartAt I x).symm y, z.1)) z.2) -
      (1 / 2 : ℝ) * metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2) +
      ell ((extChartAt I x).symm z.2, z.1) / (2 * z.1) = 0
  rw [ht, hs]
  exact heq hzOld

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
