module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import DifferentialGeometry.Analysis.Integration.UniformConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointScalarContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointScalarConvergence

@[expose] public section

noncomputable section


namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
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

local instance instMeasurableSpacePoleEndpointScalarIntegralConvergence : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_scalar_chart_tendstoUniformlyOn
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target) :
    TendstoUniformlyOn
      (fun k (z : E × ℝ) => ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)))
      (fun z => metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1))
      atTop (K ×ˢ Icc a c) := by
  let J : Set P.M := (extChartAt I x).symm '' K
  have hJ : IsCompact J :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt)
  have hu := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_scalar (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R co (c := c) ha hJ
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro epsilon hepsilon
  filter_upwards [hrho.eventually (hu epsilon hepsilon)] with k hk
  intro z hz
  exact hk (z.2, (extChartAt I x).symm z.1) ⟨hz.2, mem_image_of_mem _ hz.1⟩

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_scalar_limit_chart_continuousOn
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target) :
    ContinuousOn
      (fun z : E × ℝ => metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1))
      (K ×ˢ Icc a c) := by
  have hcontinuous := Compactness.Foundations.PointedCGHMaps.eventually_continuousOn_poleEndpoint_scalar_in_chart
    F hcar hreg b hbmem tau q hsigma Phi co.φ co.strictMono.tendsto_atTop x hK hKt (c := c) ha
  have hu := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_scalar_chart_tendstoUniformlyOn (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R co (c := c) ha id tendsto_id x hK hKt
  exact hu.continuousOn hcontinuous.frequently

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrableOn_poleEndpoint_scalar_limit_chart
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target)
    (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a c)) :
    IntegrableOn
      (fun z : E × ℝ => w z *
        metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1))
      (K ×ˢ Icc a c)
      ((DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
        (volume : Measure ℝ)) := by
  have hcont := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_scalar_limit_chart_continuousOn (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R co (c := c) ha x hK hKt
  exact (hw.mul hcont).integrableOn_compact (hK.prod isCompact_Icc)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_integral_poleEndpoint_scalar_chart
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target)
    (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a c)) :
    let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
      (volume : Measure ℝ)
    Tendsto (fun k => ∫ z in K ×ˢ Icc a c, w z *
      ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) ∂ν) atTop
      (𝓝 (∫ z in K ×ˢ Icc a c, w z *
        metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1) ∂ν)) := by
  let C : Set (E × ℝ) := K ×ˢ Icc a c
  let f : ℕ → E × ℝ → ℝ := fun k z =>
    ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1))
  let f₀ : E × ℝ → ℝ := fun z =>
    metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1)
  have hC : IsCompact C := hK.prod isCompact_Icc
  have hu : TendstoUniformlyOn f f₀ atTop C :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_scalar_chart_tendstoUniformlyOn (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R co ha rho hrho x hK hKt
  have hcontinuous : ∀ᶠ k in atTop, ContinuousOn (f k) C :=
    Compactness.Foundations.PointedCGHMaps.eventually_continuousOn_poleEndpoint_scalar_in_chart
      F hcar hreg b hbmem tau q hsigma Phi (co.φ ∘ rho)
      (co.strictMono.tendsto_atTop.comp hrho) x hK hKt (c := c) ha
  let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
    (volume : Measure ℝ)
  have hmain := DifferentialGeometry.Analysis.tendsto_integral_mul_of_tendstoUniformlyOn
    (μ := ν) (s := C) (w := w) (f := f₀) (g := fun _ => (1 : ℝ))
    (f_k := f) (g_k := fun _ _ => (1 : ℝ)) hC hw hu
    (tendsto_const_nhds.tendstoUniformlyOn_const C) hcontinuous
    (Eventually.of_forall fun _ => continuousOn_const (c := (1 : ℝ)) (s := C))
  simpa only [mul_one] using hmain.2.2

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
