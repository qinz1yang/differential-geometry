module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Integration.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Integration.UniformConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.VolumeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointScalarContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointScalarConvergence
public import DifferentialGeometry.Geometry.Metric.ChartDensity

@[expose] public section

noncomputable section

section PoleEndpointDensityScalarIntegral

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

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
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

local instance instMeasurableSpacePoleEndpointDensityScalarIntegral : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

theorem continuousOn_poleEndpoint_chartDensity
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (k : ℕ) {a c : ℝ} (ha : 1 ≤ a) (x : P.M) {K : Set E}
    (hKt : K ⊆ (extChartAt I x).target) :
    ContinuousOn (fun z : E × ℝ =>
      chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - z.2)) x
        ((extChartAt I x).symm z.1)) (K ×ˢ Icc a c) := by
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := P.M) (Y).D :=
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily (I := I) (M := P.M)
      (fun t => Compactness.Fields.gSeqExt Phi R bf hsrc k t)).restrict (Y).D
  have hgram : ContinuousOn (Operator.Family.Gram.chartGramOp G x) ((Y).D.carrier ×ˢ K) :=
    Compactness.Fields.continuousOn_chartGramOp_gSeqExt Phi R bf hsrc htgt k x hKt
  have hd := Geometry.Metric.continuousOn_chartDensity_of_continuousOn_chartGram G x hgram
  have hpair : ContinuousOn (fun z : E × ℝ => (1 - z.2, z.1)) (K ×ˢ Icc a c) :=
    (continuousOn_const.sub continuousOn_snd).prodMk continuousOn_fst
  have hmaps : MapsTo (fun z : E × ℝ => (1 - z.2, z.1))
      (K ×ˢ Icc a c) ((Y).D.carrier ×ˢ K) := by
    intro z hz
    refine ⟨?_, hz.1⟩
    change 1 - z.2 ∈ Neck.ancientTimeInterval.carrier
    rw [Neck.ancientTimeInterval_carrier]
    change 1 - z.2 ≤ 0
    linarith [hz.2.1]
  simpa only [G, DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily.restrict_metric, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.lcMetricFamily,
    Function.comp_def] using hd.comp hpair hmaps

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_chartDensity
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target) :
    TendstoUniformlyOn
      (fun k (z : E × ℝ) =>
        chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
          ((extChartAt I x).symm z.1))
      (fun z => chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1))
      atTop (K ×ˢ Icc a c) := by
  let C : Set (E × ℝ) := K ×ˢ Icc a c
  obtain ⟨n, hn⟩ := exists_nat_ge (c - 1)
  let cw := Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow Phi co n
  have hcarrier : Icc (-(n : ℝ)) 0 ⊆ (Y).D.carrier := by
    intro s hs
    change s ∈ Neck.ancientTimeInterval.carrier
    simpa only [Neck.ancientTimeInterval_carrier, mem_Iic] using hs.2
  have htau (z : C) : 1 - z.val.2 ∈ Icc (-(n : ℝ)) 0 := by
    exact ⟨by linarith [z.property.2.2], by linarith [z.property.2.1]⟩
  have hstationary : TendstoUniformly (fun _ : ℕ => fun z : C => z.val.1)
      (fun z : C => z.val.1) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro epsilon hepsilon
    exact Eventually.of_forall fun _ z => by simpa only [dist_self] using hepsilon
  have hd := cw.tendstoUniformly_chartDensity_of_subset_carrier
    Phi R bf hsrc htgt (-(n : ℝ)) 0 x hKt hK hcarrier
    htau (Eventually.of_forall fun _ z => z.property.1)
    (fun z => z.property.1) hstationary
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  filter_upwards [hrho.eventually ((Metric.tendstoUniformly_iff.mp hd) epsilon hepsilon)]
    with k hk
  intro z hz
  simpa only [cw, Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow, Function.comp_apply] using hk ⟨z, hz⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.continuousOn_poleEndpoint_chartDensity_limit
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target) :
    ContinuousOn (fun z : E × ℝ =>
      chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)) (K ×ˢ Icc a c) := by
  have hu := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_chartDensity (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R co (c := c) ha id tendsto_id x hK hKt
  apply hu.continuousOn
  exact (Eventually.of_forall fun k => continuousOn_poleEndpoint_chartDensity
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc htgt (co.φ k) ha x hKt).frequently

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrableOn_and_tendsto_integral_poleEndpoint_chartDensity_mul_scalar
    [NeZero (Module.finrank ℝ E)]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    {a c : ℝ} (ha : 1 ≤ a) (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target)
    (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a c)) :
    let ν := (modelHaar (E := E)).prod (volume : Measure ℝ)
    let f := fun k (z : E × ℝ) =>
      w z * chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1) *
      ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1))
    let f₀ := fun z : E × ℝ =>
      w z * chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1) *
        metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1)
    IntegrableOn f₀ (K ×ˢ Icc a c) ν ∧
      (∀ᶠ k in atTop, IntegrableOn (f k) (K ×ˢ Icc a c) ν) ∧
      Tendsto (fun k => ∫ z in K ×ˢ Icc a c, f k z ∂ν) atTop
        (𝓝 (∫ z in K ×ˢ Icc a c, f₀ z ∂ν)) := by
  let ν := (modelHaar (E := E)).prod (volume : Measure ℝ)
  let C : Set (E × ℝ) := K ×ˢ Icc a c
  let density : ℕ → E × ℝ → ℝ := fun k z =>
    chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
      ((extChartAt I x).symm z.1)
  let density₀ : E × ℝ → ℝ := fun z =>
    chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
  let scalar : ℕ → E × ℝ → ℝ := fun k z =>
    ((U).term (phi (co.φ (rho k)))).S.scalar (-z.2)
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1))
  let scalar₀ : E × ℝ → ℝ := fun z =>
    metricScalarAt (co.gInf (1 - z.2)) ((extChartAt I x).symm z.1)
  have hC : IsCompact C := hK.prod isCompact_Icc
  have hDensity : TendstoUniformlyOn density density₀ atTop C :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_chartDensity (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R co ha rho hrho x hK hKt
  have hDensityCont (k : ℕ) : ContinuousOn (density k) C :=
    continuousOn_poleEndpoint_chartDensity
      F hcar hreg b hbmem tau q hsigma Phi R bf hsrc htgt (co.φ (rho k)) ha x hKt
  have hDensity₀ : ContinuousOn density₀ C :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.continuousOn_poleEndpoint_chartDensity_limit (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R co ha x hK hKt
  have hScalar : TendstoUniformlyOn scalar scalar₀ atTop C := by
    let J : Set P.M := (extChartAt I x).symm '' K
    have hJ : IsCompact J :=
      hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt)
    have hu := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_scalar (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R co (c := c) ha hJ
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [hrho.eventually
      (Metric.tendstoUniformlyOn_iff.mp hu epsilon hepsilon)] with k hk
    intro z hz
    exact hk (z.2, (extChartAt I x).symm z.1) ⟨hz.2, mem_image_of_mem _ hz.1⟩
  have hScalarCont : ∀ᶠ k in atTop, ContinuousOn (scalar k) C := by
    exact Compactness.Foundations.PointedCGHMaps.eventually_continuousOn_poleEndpoint_scalar_in_chart
        F hcar hreg b hbmem tau q hsigma Phi (co.φ ∘ rho)
        (co.strictMono.tendsto_atTop.comp hrho) x hK hKt (c := c) ha
  have hScalar₀ : ContinuousOn scalar₀ C := hScalar.continuousOn hScalarCont.frequently
  have hmain := DifferentialGeometry.Analysis.tendsto_integral_mul_of_tendstoUniformlyOn
    (μ := ν) (s := C) hC hw hDensity hScalar
    (Eventually.of_forall hDensityCont) hScalarCont
  simpa only [density, scalar, ν, C] using hmain

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointDensityScalarIntegral

section PoleEndpointLogarithmicZeroOrder

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Chart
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

local instance instMeasurableSpacePoleEndpointLogarithmicZeroOrder : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_tendsto_integral_poleEndpoint_chartDensity_mul_sub_redLength
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {a c A : ℝ}
    (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I x).target)
    (hKJ : MapsTo (extChartAt I x).symm K J)
    (c₀ : ℝ) (w : E × ℝ → ℝ) (hw : ContinuousOn w (K ×ˢ Icc a c)) :
    let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
      (volume : Measure ℝ)
    let Fk := fun k (z : E × ℝ) =>
      chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
        ((extChartAt I x).symm z.1) * w z *
        (c₀ - redLength ((U).term (phi (co.φ (rho k)))).S 0 p
          (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) z.2)
    let F₀ := fun z : E × ℝ =>
      chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1) * w z *
        (c₀ - ell ((extChartAt I x).symm z.1, z.2))
    (∀ᶠ k in atTop, IntegrableOn (Fk k) (K ×ˢ Icc a c) ν) ∧
      IntegrableOn F₀ (K ×ˢ Icc a c) ν ∧
      Tendsto (fun k => ∫ z in K ×ˢ Icc a c, Fk k z ∂ν) atTop
        (𝓝 (∫ z in K ×ˢ Icc a c, F₀ z ∂ν)) := by
  let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
    (volume : Measure ℝ)
  let C : Set (E × ℝ) := K ×ˢ Icc a c
  let f : ℕ → E × ℝ → ℝ := fun k z =>
    redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) z.2
  let f₀ : E × ℝ → ℝ := fun z => ell ((extChartAt I x).symm z.1, z.2)
  let r : ℕ → E × ℝ → ℝ := fun k z =>
    chartDensity (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - z.2)) x
      ((extChartAt I x).symm z.1)
  let r₀ : E × ℝ → ℝ := fun z =>
    chartDensity (co.gInf (1 - z.2)) x ((extChartAt I x).symm z.1)
  let G := fun k z => r k z * w z * (c₀ - f k z)
  let G₀ := fun z => r₀ z * w z * (c₀ - f₀ z)
  change (∀ᶠ k in atTop, IntegrableOn (G k) C ν) ∧
    IntegrableOn G₀ C ν ∧
      Tendsto (fun k => ∫ z in C, G k z ∂ν) atTop (𝓝 (∫ z in C, G₀ z ∂ν))
  have hC : IsCompact C := hK.prod isCompact_Icc
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hcoord : ContinuousOn
      (fun z : E × ℝ => ((extChartAt I x).symm z.1, z.2)) C :=
    (((continuousOn_extChartAt_symm x).mono hKt).comp continuous_fst.continuousOn
      Set.mapsTo_fst_prod).prodMk continuous_snd.continuousOn
  have hcoordJ : MapsTo (fun z : E × ℝ => ((extChartAt I x).symm z.1, z.2))
      C (J ×ˢ Icc a c) := fun _ hz => ⟨hKJ hz.1, hz.2⟩
  have hf : ∀ᶠ k in atTop, ContinuousOn (f k) C := by
    filter_upwards [hrho.eventually
      (Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_continuousOn_poleEndpoint_redLength_on_compact_time_interval
        F hcar hreg b hbmem tau q hsigma Phi R co kappa hancient p hJ
        (c := c) ha0 hbase)] with k hk
    simpa only [f, Function.comp_def] using hk.comp hcoord hcoordJ
  have hr (k : ℕ) : ContinuousOn (r k) C :=
    continuousOn_poleEndpoint_chartDensity F hcar hreg b hbmem tau q hsigma
      Phi R bf hsrc htgt (co.φ (rho k)) ha x hKt
  have hr₀ : ContinuousOn r₀ C :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.continuousOn_poleEndpoint_chartDensity_limit (htgt := htgt) F hcar hreg b hbmem tau q hsigma
      Phi R co ha x hK hKt
  have hru : TendstoUniformlyOn r r₀ atTop C :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.tendstoUniformlyOn_poleEndpoint_chartDensity (htgt := htgt) F hcar hreg b hbmem tau q hsigma
      Phi R co ha rho hrho x hK hKt
  have hsource : ∀ᶠ k in atTop, IntegrableOn (G k) C ν := by
    filter_upwards [hf] with k hk
    exact ((hr k).mul hw |>.mul (continuousOn_const.sub hk)).integrableOn_compact hC
  obtain ⟨V, _hV, hupper⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha0 hbase
  let M := max V 0
  have hnonneg (k : ℕ) (z : E × ℝ) (hz : z ∈ C) : 0 ≤ f k z := by
    obtain ⟨B, hB⟩ := (hancient (phi (co.φ (rho k)))).globalScalarBound
    have hscalar : ∀ s ∈ Icc 0 z.2, ∀ y,
        0 ≤ ((U).term (phi (co.φ (rho k)))).S.scalar (0 - s) y := by
      intro s hs y
      have hmem : -s ∈ Neck.ancientTimeInterval.carrier := by
        rw [Neck.ancientTimeInterval_carrier]
        exact Set.mem_Iic.mpr (by linarith [hs.1])
      simpa only [zero_sub] using (hB (-s) hmem y).1
    change 0 ≤ lCost ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm z.1)) z.2 /
        (2 * Real.sqrt z.2)
    exact div_nonneg
      (lCost_nonneg_of_scalar_nonneg _ 0 (ha0.trans_le hz.2.1).le hscalar _ _)
      (by positivity)
  let bound : E × ℝ → ℝ := fun z =>
    (‖r₀ z‖ + 1) * ‖w z‖ * (‖c₀‖ + M)
  have hbound : ∀ᶠ k in atTop, ∀ᵐ z ∂ν.restrict C, ‖G k z‖ ≤ bound z := by
    filter_upwards [hrho.eventually hupper,
      Metric.tendstoUniformlyOn_iff.mp hru 1 zero_lt_one] with k hk hkr
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    have hrf : ‖r k z - r₀ z‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hkr z hz
    have hrbound : ‖r k z‖ ≤ ‖r₀ z‖ + 1 := by
      have ht := norm_add_le (r k z - r₀ z) (r₀ z)
      rw [sub_add_cancel] at ht
      linarith
    have hfbound : ‖f k z‖ ≤ M := by
      rw [Real.norm_of_nonneg (hnonneg k z hz)]
      exact (hk _ (hKJ hz.1) _ hz.2).trans (le_max_left _ _)
    have hsub : ‖c₀ - f k z‖ ≤ ‖c₀‖ + M :=
      (norm_sub_le _ _).trans (add_le_add le_rfl hfbound)
    dsimp only [G, bound]
    rw [norm_mul, norm_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right hrbound (norm_nonneg _)) hsub
      (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
  have hboundInt : Integrable bound (ν.restrict C) :=
    (((hr₀.norm.add continuousOn_const).mul hw.norm).mul
      continuousOn_const).integrableOn_compact hC
  have hlimit : ∀ᵐ z ∂ν.restrict C,
      Tendsto (fun k => G k z) atTop (𝓝 (G₀ z)) := by
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact ((hru.tendsto_at hz).mul tendsto_const_nhds).mul
      (tendsto_const_nhds.sub (hconv _ (hKJ hz.1) _ hz.2))
  have hmeas : ∀ᶠ k in atTop, AEStronglyMeasurable (G k) (ν.restrict C) :=
    hsource.mono fun _ hk => hk.aestronglyMeasurable
  exact ⟨hsource, integrable_of_dominated_convergence bound hmeas hbound hboundInt hlimit,
    tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hboundInt hlimit⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointLogarithmicZeroOrder
