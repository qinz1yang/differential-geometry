module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientRegularPoleMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLogarithmicInequality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointRealMass
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointCutoffResidualLimit
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.GradientIntegralLinearity
public import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff.CompactBounds
public import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff.SpacetimeLipschitz
public import DifferentialGeometry.Topology.Manifold.ZeroDimensional
public import DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff.TestFunctions
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import DifferentialGeometry.Analysis.Calculus.Manifold.Rademacher
public import DifferentialGeometry.Analysis.Integration.Measure.IteratedIntegral
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.ChartLocality
public import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.PartitionOfUnity
public import DifferentialGeometry.Geometry.Coordinates.Calculus.ParametricZeroExtension
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityLipschitzTests
public import DifferentialGeometry.Topology.Manifold.CompactChartNeighborhood
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.ChartResidualTransport

@[expose] public section

section PoleEndpointDensityGlobalIntegrability

section

open Filter Set Manifold MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Coordinates.Fields (scalarOnE)
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tsupport_time_spatial_residual_slice_subset
    [T2Space M] (u ψ : ℝ × M → ℝ)
    (V : (t : ℝ) → (x : M) → TangentSpace I x) (hψ : HasCompactSupport ψ) (t : ℝ) :
    tsupport (fun x => u (t, x) * (deriv (fun s => ψ (s, x)) t +
      mvfderiv I (fun y => ψ (t, y)) x (V t x))) ⊆ Prod.snd '' tsupport ψ := by
  apply closure_minimal _ (hψ.image continuous_snd).isClosed
  intro x hx
  exact ⟨(t, x), by
    by_contra hn
    exact hx (Analysis.Integration.Measure.Chart.time_spatial_residual_eq_zero_of_notMem_tsupport u ψ V hn), rfl⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Geometry.Operator MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {μ : Measure ℝ} [Measure.IsAddHaarMeasure μ]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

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

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted
  Compactness.Foundations.PointedFlowData.smooth Compactness.Foundations.PointedFlowData.sigmaCompact Compactness.Foundations.PointedFlowData.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_density_residual_of_chart_support
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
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
    (x : P.M)
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E => ψ (z.1, (extChartAt I x).symm z.2)))
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M))
    (hψsource : Prod.snd '' tsupport ψ ⊆ (chartAt H x).source) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
    Integrable (fun t => ∫ x, residual t x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
      (volume.restrict (Ioc a' c')) := by
  let C : Set P.M := Prod.snd '' tsupport ψ
  have hC : IsCompact C := hψc.image continuous_snd
  have hCs : C ⊆ (extChartAt I x).source := by
    simpa only [extChartAt_source] using hψsource
  obtain ⟨W, hW, hCW, hWclosure, _, hJ, _, hWJ⟩ :=
    exists_open_extChartAt_image_isCompact_closure x hC hCs
  let J : Set P.M := (extChartAt I x).symm '' closure W
  have hWt : W ⊆ (extChartAt I x).target := subset_closure.trans hWclosure
  let g := fun t : ℝ => co.gInf (1 - t)
  let u : ℝ × P.M → ℝ := fun z => Real.exp (-ell (z.2, z.1) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  let f : ℝ × P.M → ℝ := fun z => ell (z.2, z.1)
  let v : ℝ × E → ℝ := fun z =>
    Operator.DirectionalDerivative.chartPullZero (I := I) x (fun y => ψ (z.1, y)) z.2
  let raw : ℝ × E → ℝ := fun z => ψ (z.1, (extChartAt I x).symm z.2)
  let B := fun z : ℝ × E => chartGradientBilin (g z.1) x ((extChartAt I x).symm z.2)
  let d := fun z : ℝ × E =>
    fderiv ℝ (fun y : E => ell ((extChartAt I x).symm y, z.1)) z.2
  let Q : ℝ × E → ℝ := fun z => chartDensity (g z.1) x ((extChartAt I x).symm z.2) *
    (u (z.1, (extChartAt I x).symm z.2) *
      (deriv (fun t => raw (t, z.2)) z.1 +
        B z (d z) (fderiv ℝ (fun y : E => raw (z.1, y)) z.2)))
  let μ : Measure ℝ := volume.restrict (Ioo a' c')
  let ν : Measure E := (modelHaar (E := E)).restrict W
  have hvCompact : HasCompactSupport v :=
    Coordinates.Calculus.hasCompactSupport_chartPullZero_prod x hψc hψsource
  have hvSupport : tsupport v ⊆ Ioo a' c' ×ˢ W := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ :=
      Coordinates.Calculus.tsupport_chartPullZero_prod_subset_image x hψc hψsource hz
    exact ⟨(hψsupp hz').1, hCW ⟨z'.2, ⟨z', hz', rfl⟩, rfl⟩⟩
  let Ω : Set (ℝ × E) := Ioo a c ×ˢ (extChartAt I x).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) x)
  have hvLocal : LocallyLipschitzOn Ω v := by
    intro z hz
    obtain ⟨K, V, hV, hLip⟩ := hψ hz
    refine ⟨K, V ∩ Ω, inter_mem hV self_mem_nhdsWithin, ?_⟩
    intro z₁ hz₁ z₂ hz₂
    dsimp only [v]
    rw [DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz₁.2.2,
      DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz₂.2.2]
    exact hLip hz₁.1 hz₂.1
  have hvAmbient : tsupport v ⊆ Ω := by
    intro z hz
    have hz' := hvSupport hz
    exact ⟨⟨haa.trans hz'.1.1, hz'.1.2.trans hcc⟩, hWt hz'.2⟩
  have hvLip : LocallyLipschitz v :=
    hvLocal.locallyLipschitz_of_tsupport_subset hΩ hvAmbient
  have hrawLip : LocallyLipschitzOn (Ioo a' c' ×ˢ W) raw :=
    hψ.mono (fun _ hz =>
      ⟨⟨haa.trans hz.1.1, hz.1.2.trans hcc⟩, hWt hz.2⟩)
  have hconvJ : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))) :=
    fun y _ t ht => hconv y t ht
  have hlimitLip : LocallyLipschitzOn (Ioo a' c' ×ˢ W)
      (fun z : ℝ × E => f (z.1, (extChartAt I x).symm z.2)) :=
    (Compactness.Fields.Open.HalfLineMetricConvergenceData.locallyLipschitzOn_poleEndpoint_redLength_limit_time_chart (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha.le hbase
      rho hrho ell hconvJ x hWt hWJ).mono
        (fun _ hz => ⟨⟨(haa.trans hz.1.1).le, (hz.1.2.trans hcc).le⟩, hz.2⟩)
  have hvInt := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_poleEndpoint_redDensity_limit_chart_residual
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
    kappa hF p hJ ha hbase rho hrho ell hconvJ x hW hWt hWJ haa hcc v
    hvLip.locallyLipschitzOn hvCompact hvSupport
  have htime (y : E) (hy : y ∈ W) :
      (fun t => v (t, y)) = fun t => raw (t, y) := by
    funext t
    exact DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ (hWt hy)
  have hspace (t : ℝ) (y : E) (hy : y ∈ W) :
      fderiv ℝ (fun z : E => v (t, z)) y =
        fderiv ℝ (fun z : E => raw (t, z)) y := by
    have hEq : (fun z : E => v (t, z)) =ᶠ[𝓝 y] fun z : E => raw (t, z) := by
      filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds (hWt hy)] with z hz
      exact DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz
    exact hEq.fderiv_eq
  have hEq : (fun z : ℝ × E => chartDensity (g z.1) x ((extChartAt I x).symm z.2) *
      u (z.1, (extChartAt I x).symm z.2) *
      (deriv (fun t => v (t, z.2)) z.1 +
        B z (d z) (fderiv ℝ (fun y : E => v (z.1, y)) z.2))) =ᵐ[
          (volume.restrict (Ioc a' c')).prod ν] Q := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hW.measurableSet)] with z hz
    dsimp only [Q]
    rw [htime z.2 hz.2, hspace z.1 z.2 hz.2, mul_assoc]
  have hQInt : Integrable Q ((volume.restrict (Ioc a' c')).prod ν) := hvInt.congr hEq
  have hQIntOpen : Integrable Q (μ.prod ν) := by
    simpa only [μ, restrict_Ioo_eq_restrict_Ioc] using hQInt
  have hslice : ∀ᵐ t ∂volume, t ∈ Ioo a' c' → Integrable (fun y => Q (t, y)) ν :=
    (ae_restrict_iff' measurableSet_Ioo).mp hQIntOpen.prod_right_ae
  have hψW : ∀ z ∈ tsupport ψ, extChartAt I x z.2 ∈ W := by
    intro z hz
    exact hCW ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have htransport :=
    Analysis.Integration.Measure.Chart.ae_integrable_and_integral_time_gradient_residual_eq_chartDensity
      (μ := volume) g x u f ψ isOpen_Ioo hW hWt hψc hψsource hψW
      hlimitLip hrawLip hslice
  let intrinsic := fun (t : ℝ) (y : P.M) => u (t, y) *
    (deriv (fun s => ψ (s, y)) t +
      (g t).inner y (gradientFun (g t) (fun z => f (t, z)) y)
        (gradientFun (g t) (fun z => ψ (t, z)) y))
  have htransportOpen : ∀ᵐ t ∂μ,
      Integrable (intrinsic t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) ∧
        (∫ y, intrinsic t y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) =
          ∫ y, Q (t, y) ∂ν :=
    (ae_restrict_iff' measurableSet_Ioo).mpr htransport
  have hspatial : ∀ᵐ t ∂μ, Integrable (intrinsic t)
      (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) :=
    htransportOpen.mono fun _ h => h.1
  have hintegral : (fun t => ∫ y, intrinsic t y
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) =ᵐ[μ]
      (fun t => ∫ y, Q (t, y) ∂ν) := htransportOpen.mono fun _ h => h.2
  have houter : Integrable
      (fun t => ∫ y, intrinsic t y
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) μ :=
    hQIntOpen.integral_prod_left.congr hintegral.symm
  simpa only [μ, restrict_Ioo_eq_restrict_Ioc] using And.intro hspatial houter

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_poleEndpoint_redDensity_limit_residual
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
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
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : ∀ x : P.M, LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E => ψ (z.1, (extChartAt I x).symm z.2)))
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M)) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
    Integrable (fun t => ∫ x, residual t x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
      (volume.restrict (Ioc a' c')) := by
  classical
  let : MeasurableSpace P.M := borel P.M
  let g := fun t : ℝ => co.gInf (1 - t)
  let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  let V : (t : ℝ) → (x : P.M) → TangentSpace I x :=
    fun t x => gradientFun (g t) (fun y => ell (y, t)) x
  let Aop : ∀ z : ℝ × P.M, (TangentSpace I z.2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun z => density z • ContinuousLinearMap.apply ℝ ℝ (V z.1 z.2)
  let L := fun (v : ℝ × P.M → ℝ) (t : ℝ) (x : P.M) =>
    density (t, x) * deriv (fun r => v (r, x)) t +
      Aop (t, x) (mvfderiv I (fun y => v (t, y)) x)
  let μ : Measure ℝ := volume.restrict (Ioc a' c')
  let ν := fun t => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)
  let ρ := Analysis.Integration.Measure.Riemannian.chartAtlasPOU I P.M
  let K := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hψc.image continuous_snd
  have hψK : ∀ t, Function.support (fun x => ψ (t, x)) ⊆ K := by
    intro t x hx
    exact ⟨(t, x), subset_tsupport ψ hx, rfl⟩
  have hρ : ρ.IsSubordinate (fun i : P.M => (chartAt H i).source) :=
    Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I P.M
  let v := fun (i : P.M) (z : ℝ × P.M) => ρ i z.2 * ψ z
  have hvc (i : P.M) : HasCompactSupport (v i) := hψc.mul_left
  have hvs (i : P.M) : tsupport (v i) ⊆ tsupport ψ := tsupport_mul_subset_right
  have hvsource (i : P.M) : Prod.snd '' tsupport (v i) ⊆ (chartAt H i).source := by
    rintro x ⟨z, hz, rfl⟩
    apply hρ i
    exact tsupport_comp_subset_preimage (f := Prod.snd) (ρ i) continuous_snd
      (tsupport_mul_subset_left hz)
  have hv (i : P.M) : LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I i).target)
      (fun z : ℝ × E => v i (z.1, (extChartAt I i).symm z.2)) :=
    DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_mul i (ρ i).contMDiff (hψ i)
  have hlocal (i : P.M) :
      (∀ᵐ t ∂μ, Integrable (L (v i) t) (ν t)) ∧
      Integrable (fun t => ∫ x, L (v i) t x ∂ν t) μ := by
    have h := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_density_residual_of_chart_support
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
      kappa hF p ha hbase rho hrho ell hconv i haa hcc (v i) (hv i) (hvc i)
      ((hvs i).trans hψsupp) (hvsource i)
    simpa only [inner_gradientFun_eq_mvfderiv, L, Aop, V, g, density, μ, ν,
      smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_add] using h
  have hlocalFinite : ∀ᵐ t ∂μ, ∀ i ∈ ρ.toPartitionOfUnity.fintsupportOn K hK,
      Integrable (L (v i) t) (ν t) :=
    (Filter.eventually_all_finset _).2 (fun i _ => (hlocal i).1)
  have htest : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
      MDifferentiableAt I 𝓘(ℝ) (fun y => ψ (t, y)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact DifferentialGeometry.Analysis.Calculus.Manifold.ae_mdifferentiableAt_slice_of_chart_locallyLipschitzOn
      g hψ ⟨haa.trans ht.1, ht.2.trans_lt hcc⟩
  have hspatial : ∀ᵐ t ∂μ, Integrable (L ψ t) (ν t) := by
    filter_upwards [htest, hlocalFinite] with t hft hint
    apply (integrable_finsetSum _ hint).congr
    filter_upwards [hft] with x hx
    change (∑ i ∈ ρ.toPartitionOfUnity.fintsupportOn K hK,
      (density (t, x) * deriv (fun r => ρ i x * ψ (r, x)) t +
        Aop (t, x) (mvfderiv I (fun y => ρ i y * ψ (t, y)) x))) = L ψ t x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ρ.sum_deriv_mul_fintsupportOn hK hψK (fun _ => subset_univ _) t x,
      ← map_sum, ρ.sum_mvfderiv_mul_fintsupportOn hK (hψK t) (subset_univ _) hx]
  have houter :=
    (ρ.integrable_and_integral_integral_time_spatial_derivative_eq_sum_fintsupportOn
      μ ν hK hψK (fun _ => subset_univ _) htest density Aop hlocalFinite
      (fun i _ => (hlocal i).2)).1
  simpa only [inner_gradientFun_eq_mvfderiv, L, Aop, V, g, density, μ, ν,
    smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_add] using
    And.intro hspatial houter

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_poleEndpoint_redDensity_limit_residual_of_contMDiff
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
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
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M)) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
    Integrable (fun t => ∫ x, residual t x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
      (volume.restrict (Ioc a' c')) := by
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_poleEndpoint_redDensity_limit_residual
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co kappa hF p ha hbase
    rho hrho ell hconv haa hcc ψ
    (fun x => DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_contMDiff
      (S := Ioo a c) x hψ) hψc hψsupp

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

end PoleEndpointDensityGlobalIntegrability

section PoleEndpointDensityGlobalLipschitz

section

open Filter Set Manifold MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Coordinates.Fields (scalarOnE)
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instMeasurableSpacePoleEndpointDensityGlobalLipschitz : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open Filter Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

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

local instance instMeasurableSpacePoleEndpointDensityGlobalLipschitz4 : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [local instance] covectorNormedAddCommGroup covectorNormedSpace

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_density_subsolution_of_chart_support
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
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
    (x : P.M)
    (hlog : ∀ W : Set E, IsOpen W → IsCompact (closure W) →
      closure W ⊆ (extChartAt I x).target →
      ∀ v : ℝ × E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ Ioo a c ×ˢ W → (∀ z, 0 ≤ v z) →
      let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
      let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
      let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let ρ := fun z => chartDensity (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
      0 ≤ ∫ z, ρ z *
        (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
            ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * v z +
          B z (d z) (fderiv ℝ (fun y => v (z.1, y)) z.2))
        ∂(volume : Measure ℝ).prod (modelHaar (E := E)))
    {a' c' : ℝ} (haa : a < a') (hac : a' ≤ c') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E => ψ (z.1, (extChartAt I x).symm z.2)))
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M))
    (hψnonneg : ∀ z, 0 ≤ ψ z)
    (hψsource : Prod.snd '' tsupport ψ ⊆ (chartAt H x).source) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
    Integrable (fun t => ∫ x, residual t x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
      (volume.restrict (Ioc a' c')) ∧
    0 ≤ ∫ t, ∫ x, residual t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)
      ∂volume.restrict (Ioc a' c') := by
  let C : Set P.M := Prod.snd '' tsupport ψ
  have hC : IsCompact C := hψc.image continuous_snd
  have hCs : C ⊆ (extChartAt I x).source := by
    simpa only [extChartAt_source] using hψsource
  obtain ⟨W, hW, hCW, hWclosure, hWcompact, hJ, _, hWJ⟩ :=
    exists_open_extChartAt_image_isCompact_closure x hC hCs
  let J : Set P.M := (extChartAt I x).symm '' closure W
  have hWt : W ⊆ (extChartAt I x).target := subset_closure.trans hWclosure
  let g := fun t : ℝ => co.gInf (1 - t)
  let u : ℝ × P.M → ℝ := fun z => Real.exp (-ell (z.2, z.1) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  let f : ℝ × P.M → ℝ := fun z => ell (z.2, z.1)
  let v : ℝ × E → ℝ := fun z =>
    Operator.DirectionalDerivative.chartPullZero (I := I) x (fun y => ψ (z.1, y)) z.2
  let raw : ℝ × E → ℝ := fun z => ψ (z.1, (extChartAt I x).symm z.2)
  let B := fun z : ℝ × E => chartGradientBilin (g z.1) x ((extChartAt I x).symm z.2)
  let d := fun z : ℝ × E =>
    fderiv ℝ (fun y : E => ell ((extChartAt I x).symm y, z.1)) z.2
  let Q : ℝ × E → ℝ := fun z => chartDensity (g z.1) x ((extChartAt I x).symm z.2) *
    (u (z.1, (extChartAt I x).symm z.2) *
      (deriv (fun t => raw (t, z.2)) z.1 +
        B z (d z) (fderiv ℝ (fun y : E => raw (z.1, y)) z.2)))
  let μ : Measure ℝ := volume.restrict (Ioo a' c')
  let ν : Measure E := (modelHaar (E := E)).restrict W
  have hvCompact : HasCompactSupport v :=
    Coordinates.Calculus.hasCompactSupport_chartPullZero_prod x hψc hψsource
  have hvSupport : tsupport v ⊆ Ioo a' c' ×ˢ W := by
    intro z hz
    obtain ⟨z', hz', rfl⟩ :=
      Coordinates.Calculus.tsupport_chartPullZero_prod_subset_image x hψc hψsource hz
    exact ⟨(hψsupp hz').1, hCW ⟨z'.2, ⟨z', hz', rfl⟩, rfl⟩⟩
  have hvNonneg : ∀ z, 0 ≤ v z := by
    intro z
    by_cases hz : z.2 ∈ (extChartAt I x).target
    · simpa only [v, DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz,
        Coordinates.Fields.scalarOnE_def] using hψnonneg (z.1, (extChartAt I x).symm z.2)
    · simp only [v, DifferentialGeometry.Geometry.Operator.chartPullZero_nmem x _ hz, le_refl]
  let Ω : Set (ℝ × E) := Ioo a c ×ˢ (extChartAt I x).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) x)
  have hvLocal : LocallyLipschitzOn Ω v := by
    intro z hz
    obtain ⟨K, V, hV, hLip⟩ := hψ hz
    refine ⟨K, V ∩ Ω, inter_mem hV self_mem_nhdsWithin, ?_⟩
    intro z₁ hz₁ z₂ hz₂
    dsimp only [v]
    rw [DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz₁.2.2,
      DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz₂.2.2]
    exact hLip hz₁.1 hz₂.1
  have hvAmbient : tsupport v ⊆ Ω := by
    intro z hz
    have hz' := hvSupport hz
    exact ⟨⟨haa.trans hz'.1.1, hz'.1.2.trans hcc⟩, hWt hz'.2⟩
  have hvLip : LocallyLipschitz v :=
    hvLocal.locallyLipschitz_of_tsupport_subset hΩ hvAmbient
  have hrawLip : LocallyLipschitzOn (Ioo a' c' ×ˢ W) raw :=
    hψ.mono (fun _ hz =>
      ⟨⟨haa.trans hz.1.1, hz.1.2.trans hcc⟩, hWt hz.2⟩)
  have hconvJ : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))) :=
    fun y _ t ht => hconv y t ht
  have hlimitLip : LocallyLipschitzOn (Ioo a' c' ×ˢ W)
      (fun z : ℝ × E => f (z.1, (extChartAt I x).symm z.2)) :=
    (Compactness.Fields.Open.HalfLineMetricConvergenceData.locallyLipschitzOn_poleEndpoint_redLength_limit_time_chart (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha.le hbase
      rho hrho ell hconvJ x hWt hWJ).mono
        (fun _ hz => ⟨⟨(haa.trans hz.1.1).le, (hz.1.2.trans hcc).le⟩, hz.2⟩)
  obtain ⟨hvInt, hvNonnegative⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_poleEndpoint_redDensity_limit_subsolution_of_logarithmic_inequality
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
      hcomplete hboundary kappa hF p hJ ha hbase rho hrho ell hconvJ
      x hW hWt hWJ (hlog W hW hWcompact hWclosure) haa hac hcc v
      hvLip.locallyLipschitzOn hvCompact hvSupport hvNonneg
  have htime (y : E) (hy : y ∈ W) :
      (fun t => v (t, y)) = fun t => raw (t, y) := by
    funext t
    exact DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ (hWt hy)
  have hspace (t : ℝ) (y : E) (hy : y ∈ W) :
      fderiv ℝ (fun z : E => v (t, z)) y =
        fderiv ℝ (fun z : E => raw (t, z)) y := by
    have hEq : (fun z : E => v (t, z)) =ᶠ[𝓝 y] fun z : E => raw (t, z) := by
      filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds (hWt hy)] with z hz
      exact DifferentialGeometry.Geometry.Operator.chartPullZero_mem x _ hz
    exact hEq.fderiv_eq
  have hEq : (fun z : ℝ × E => chartDensity (g z.1) x ((extChartAt I x).symm z.2) *
      u (z.1, (extChartAt I x).symm z.2) *
      (deriv (fun t => v (t, z.2)) z.1 +
        B z (d z) (fderiv ℝ (fun y : E => v (z.1, y)) z.2))) =ᵐ[
          (volume.restrict (Ioc a' c')).prod ν] Q := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hW.measurableSet)] with z hz
    dsimp only [Q]
    rw [htime z.2 hz.2, hspace z.1 z.2 hz.2, mul_assoc]
  have hQInt : Integrable Q ((volume.restrict (Ioc a' c')).prod ν) := hvInt.congr hEq
  have hQNonnegative : 0 ≤ ∫ z, Q z ∂(volume.restrict (Ioc a' c')).prod ν := by
    rw [← integral_congr_ae hEq]
    exact hvNonnegative
  have hQIntOpen : Integrable Q (μ.prod ν) := by
    simpa only [μ, restrict_Ioo_eq_restrict_Ioc] using hQInt
  have hQNonnegativeOpen : 0 ≤ ∫ z, Q z ∂μ.prod ν := by
    simpa only [μ, restrict_Ioo_eq_restrict_Ioc] using hQNonnegative
  have hslice : ∀ᵐ t ∂volume, t ∈ Ioo a' c' → Integrable (fun y => Q (t, y)) ν :=
    (ae_restrict_iff' measurableSet_Ioo).mp hQIntOpen.prod_right_ae
  have hψW : ∀ z ∈ tsupport ψ, extChartAt I x z.2 ∈ W := by
    intro z hz
    exact hCW ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have htransport :=
    Analysis.Integration.Measure.Chart.ae_integrable_and_integral_time_gradient_residual_eq_chartDensity
      (μ := volume) g x u f ψ isOpen_Ioo hW hWt hψc hψsource hψW
      hlimitLip hrawLip hslice
  let intrinsic := fun (t : ℝ) (y : P.M) => u (t, y) *
    (deriv (fun s => ψ (s, y)) t +
      (g t).inner y (gradientFun (g t) (fun z => f (t, z)) y)
        (gradientFun (g t) (fun z => ψ (t, z)) y))
  have htransportOpen : ∀ᵐ t ∂μ,
      Integrable (intrinsic t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) ∧
        (∫ y, intrinsic t y ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) =
          ∫ y, Q (t, y) ∂ν :=
    (ae_restrict_iff' measurableSet_Ioo).mpr htransport
  have hout := DifferentialGeometry.Analysis.Integration.Measure.integrable_and_integral_nonneg_of_ae_spatial_integral_eq
    (mX := borel P.M)
    μ ν (fun t => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
    Q intrinsic hQIntOpen hQNonnegativeOpen htransportOpen
  simpa only [μ, restrict_Ioo_eq_restrict_Ioc] using hout

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_subsolution_of_chart_logarithmic_inequality
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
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
    (hlog : ∀ (x : P.M) (W : Set E), IsOpen W → IsCompact (closure W) →
      closure W ⊆ (extChartAt I x).target →
      ∀ v : ℝ × E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ Ioo a c ×ˢ W → (∀ z, 0 ≤ v z) →
      let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
      let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
      let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let ρ := fun z => chartDensity (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
      0 ≤ ∫ z, ρ z *
        (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
            ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * v z +
          B z (d z) (fderiv ℝ (fun y => v (z.1, y)) z.2))
        ∂(volume : Measure ℝ).prod (modelHaar (E := E)))
    {a' c' : ℝ} (haa : a < a') (hac : a' ≤ c') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : ∀ x : P.M, LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I x).target)
      (fun z : ℝ × E => ψ (z.1, (extChartAt I x).symm z.2)))
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M))
    (hψnonneg : ∀ z, 0 ≤ ψ z) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
    Integrable (fun t => ∫ x, residual t x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
      (volume.restrict (Ioc a' c')) ∧
    0 ≤ ∫ t, ∫ x, residual t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)
      ∂volume.restrict (Ioc a' c') := by
  classical
  let g := fun t : ℝ => co.gInf (1 - t)
  let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  let V : (t : ℝ) → (x : P.M) → TangentSpace I x :=
    fun t x => gradientFun (g t) (fun y => ell (y, t)) x
  let Aop : ∀ z : ℝ × P.M, (TangentSpace I z.2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun z => density z • ContinuousLinearMap.apply ℝ ℝ (V z.1 z.2)
  let L := fun (v : ℝ × P.M → ℝ) (t : ℝ) (x : P.M) =>
    density (t, x) * deriv (fun r => v (r, x)) t +
      Aop (t, x) (mvfderiv I (fun y => v (t, y)) x)
  let μ : Measure ℝ := volume.restrict (Ioc a' c')
  let ν := fun t => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)
  let ρ := Analysis.Integration.Measure.Riemannian.chartAtlasPOU I P.M
  let K := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hψc.image continuous_snd
  have hψK : ∀ t, Function.support (fun x => ψ (t, x)) ⊆ K := by
    intro t x hx
    exact ⟨(t, x), subset_tsupport ψ hx, rfl⟩
  have hρ : ρ.IsSubordinate (fun i : P.M => (chartAt H i).source) :=
    Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I P.M
  let v := fun (i : P.M) (z : ℝ × P.M) => ρ i z.2 * ψ z
  have hvc (i : P.M) : HasCompactSupport (v i) := hψc.mul_left
  have hvs (i : P.M) : tsupport (v i) ⊆ tsupport ψ := tsupport_mul_subset_right
  have hvsource (i : P.M) : Prod.snd '' tsupport (v i) ⊆ (chartAt H i).source := by
    rintro x ⟨z, hz, rfl⟩
    apply hρ i
    exact tsupport_comp_subset_preimage (f := Prod.snd) (ρ i) continuous_snd
      (tsupport_mul_subset_left hz)
  have hv (i : P.M) : LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I i).target)
      (fun z : ℝ × E => v i (z.1, (extChartAt I i).symm z.2)) :=
    DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_mul i (ρ i).contMDiff (hψ i)
  have hvnonneg (i : P.M) (z : ℝ × P.M) : 0 ≤ v i z :=
    mul_nonneg (ρ.nonneg i z.2) (hψnonneg z)
  have hlocal (i : P.M) :
      (∀ᵐ t ∂μ, Integrable (L (v i) t) (ν t)) ∧
      Integrable (fun t => ∫ x, L (v i) t x ∂ν t) μ ∧
      0 ≤ ∫ t, ∫ x, L (v i) t x ∂ν t ∂μ := by
    have h := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_density_subsolution_of_chart_support
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
      hcomplete hboundary kappa hF p ha hbase rho hrho ell hconv i (hlog i)
      haa hac hcc (v i) (hv i) (hvc i) ((hvs i).trans hψsupp) (hvnonneg i)
      (hvsource i)
    simpa only [inner_gradientFun_eq_mvfderiv, L, Aop, V, g, density, μ, ν,
      smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_add] using h
  have hLm (i : P.M) (t : ℝ) : HasCompactSupport (L (v i) t) := by
    have h := hasCompactSupport_time_spatial_residual_slice density (v i) V (hvc i) t
    simpa only [L, Aop, smul_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, mul_add] using h
  have hLs (i : P.M) (t : ℝ) : tsupport (L (v i) t) ⊆ (chartAt H i).source := by
    have h := (tsupport_time_spatial_residual_slice_subset density (v i) V (hvc i) t).trans
      (hvsource i)
    simpa only [L, Aop, smul_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul, mul_add] using h
  let C := fun (i : P.M) (t : ℝ) (y : E) =>
    chartDensity (g t) i ((extChartAt I i).symm y) *
      L (v i) t ((extChartAt I i).symm y)
  have hCi (i : P.M) : ∀ᵐ t ∂μ,
      Integrable (C i t) ((modelHaar (E := E)).restrict (extChartAt I i).target) := by
    filter_upwards [(hlocal i).1] with t ht
    have h := (integrable_riemannianVolumeMeasure_iff_chartDensity_of_tsupport_subset
      (g t) i (hLm i t) (by simpa only [extChartAt_source] using hLs i t)).mp ht
    simpa only [smul_eq_mul] using h
  have hCe (i : P.M) : (fun t => ∫ x, L (v i) t x ∂ν t) =ᵐ[μ]
      (fun t => ∫ y in (extChartAt I i).target, C i t y ∂(modelHaar (E := E))) := by
    filter_upwards [hCi i] with t ht
    have hm := (integrable_chartLocalMeasure_iff (g t) i (f := L (v i) t)).mpr
      (by simpa only [smul_eq_mul, C] using ht)
    exact Analysis.Integration.Measure.integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
      (g t) i (hLm i t) (hLs i t) hm.aestronglyMeasurable
  have hCfinite : ∀ᵐ t ∂μ, ∀ i ∈ ρ.toPartitionOfUnity.fintsupportOn K hK,
      Integrable (C i t) ((modelHaar (E := E)).restrict (extChartAt I i).target) := by
    exact (Filter.eventually_all_finset _).2 (fun i _ => hCi i)
  have htest : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
      MDifferentiableAt I 𝓘(ℝ) (fun y => ψ (t, y)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact DifferentialGeometry.Analysis.Calculus.Manifold.ae_mdifferentiableAt_slice_of_chart_locallyLipschitzOn
      g hψ ⟨haa.trans ht.1, ht.2.trans_lt hcc⟩
  have hout := Analysis.integrable_and_integral_parabolic_residual_nonneg_of_chart_integrals
    ρ hρ g μ hK hψK htest density Aop hCfinite
    (fun i _ => (hlocal i).2.1.congr (hCe i))
    (fun i _ => by rw [← integral_congr_ae (hCe i)]; exact (hlocal i).2.2)
  simpa only [inner_gradientFun_eq_mvfderiv, L, Aop, V, g, density, μ, ν,
    smul_apply, ContinuousLinearMap.apply_apply, smul_eq_mul, mul_add] using hout

theorem
    _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_subsolution_of_chart_logarithmic_inequality_of_contMDiff
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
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
    (hlog : ∀ (x : P.M) (W : Set E), IsOpen W → IsCompact (closure W) →
      closure W ⊆ (extChartAt I x).target →
      ∀ v : ℝ × E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ Ioo a c ×ˢ W → (∀ z, 0 ≤ v z) →
      let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
      let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
      let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let ρ := fun z => chartDensity (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
      0 ≤ ∫ z, ρ z *
        (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
            ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * v z +
          B z (d z) (fderiv ℝ (fun y => v (z.1, y)) z.2))
        ∂(volume : Measure ℝ).prod (modelHaar (E := E)))
    {a' c' : ℝ} (haa : a < a') (hac : a' ≤ c') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M))
    (hψnonneg : ∀ z, 0 ≤ ψ z) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t)
        (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
    Integrable (fun t => ∫ x, residual t x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
      (volume.restrict (Ioc a' c')) ∧
    0 ≤ ∫ t, ∫ x, residual t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)
      ∂volume.restrict (Ioc a' c') := by
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_subsolution_of_chart_logarithmic_inequality
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p ha hbase rho hrho ell hconv hlog haa hac hcc ψ
    (fun x => DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_contMDiff
      (S := Ioo a c) x hψ) hψc hψsupp hψnonneg

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

end PoleEndpointDensityGlobalLipschitz

section PoleEndpointResidualVanishing

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Set Function _root_.Manifold
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [PreconnectedSpace M]

private theorem radial_test_data
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R)
    {a c a' c' : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ Ioo a' c') :
    let φ := fun z : ℝ × M => η z.1 * DifferentialGeometry.Geometry.Metric.Distance.radialDistanceCutoff g p R z.2
    (∀ α : M,
      LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => φ (z.1, (extChartAt I α).symm z.2))) ∧
    HasCompactSupport φ ∧
    tsupport φ ⊆ Ioo a' c' ×ˢ (univ : Set M) := by
  exact DifferentialGeometry.Geometry.Metric.Distance.RadialCutoff.radialCutoff_testFunction g hg p hR (a := a) (c := c) (a' := a') (c' := c')
    hη hηc hηsupp

private theorem signed_radial_test_data
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) (d e : ℝ)
    {a c a' c' : ℝ} {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ Ioo a' c')
    {ψ : ℝ × M → ℝ}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set M)) :
    let φ := fun z : ℝ × M =>
      d * (η z.1 * DifferentialGeometry.Geometry.Metric.Distance.radialDistanceCutoff g p R z.2) + e * ψ z
    (∀ α : M,
      LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => φ (z.1, (extChartAt I α).symm z.2))) ∧
    HasCompactSupport φ ∧
    tsupport φ ⊆ Ioo a' c' ×ˢ (univ : Set M) := by
  let φ₀ := fun z : ℝ × M => η z.1 * DifferentialGeometry.Geometry.Metric.Distance.radialDistanceCutoff g p R z.2
  obtain ⟨hφ₀LL, hφ₀c, hφ₀supp⟩ :=
    radial_test_data g hg p hR (a := a) (c := c) hη hηc hηsupp
  have hdc : HasCompactSupport (fun z => d * φ₀ z) := by
    change HasCompactSupport ((fun _ : ℝ × M => d) * φ₀)
    exact hφ₀c.mul_left
  have hec : HasCompactSupport (fun z => e * ψ z) := by
    change HasCompactSupport ((fun _ : ℝ × M => e) * ψ)
    exact hψc.mul_left
  have hdsupp : tsupport (fun z => d * φ₀ z) ⊆ Ioo a' c' ×ˢ (univ : Set M) :=
    tsupport_mul_subset_right.trans hφ₀supp
  have hesupp : tsupport (fun z => e * ψ z) ⊆ Ioo a' c' ×ˢ (univ : Set M) :=
    tsupport_mul_subset_right.trans hψsupp
  have hψLL (α : M) :
      LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => ψ (z.1, (extChartAt I α).symm z.2)) := by
    have hfst :
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) 1
          (fun z : ℝ × E => z.1) (univ ×ˢ (extChartAt I α).target) := contMDiffOn_fst
    have hsnd :
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I 1
          (fun z : ℝ × E => (extChartAt I α).symm z.2)
          (univ ×ˢ (extChartAt I α).target) := by
      refine (contMDiffOn_extChartAt_symm (I := I) α).comp contMDiffOn_snd ?_
      exact fun _ hz => hz.2
    have hcomp := hψ.comp_contMDiffOn (hfst.prodMk hsnd)
    have hraw : ContDiffOn ℝ 1
        (fun z : ℝ × E => ψ (z.1, (extChartAt I α).symm z.2))
        (univ ×ˢ (extChartAt I α).target) := by
      rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod,
        ← chartedSpaceSelf_prod]
      exact hcomp
    intro z hz
    have hat : ContDiffAt ℝ 1
        (fun z : ℝ × E => ψ (z.1, (extChartAt I α).symm z.2)) z :=
      hraw.contDiffAt
        ((isOpen_univ.prod (isOpen_extChartAt_target (I := I) α)).mem_nhds
          ⟨mem_univ _, hz.2⟩)
    obtain ⟨K, V, hV, hK⟩ := hat.exists_lipschitzOnWith
    exact ⟨K, V, mem_nhdsWithin_of_mem_nhds hV, hK⟩
  have hscale (r : ℝ) : LocallyLipschitz (fun t : ℝ => r * t) :=
    (contDiff_const.mul contDiff_id : ContDiff ℝ 1 (fun t : ℝ => r * t)).locallyLipschitz
  refine ⟨?_, ?_, ?_⟩
  · intro α
    have hd : LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => d * φ₀ (z.1, (extChartAt I α).symm z.2)) :=
      (hscale d).locallyLipschitzOn.comp (hφ₀LL α) (mapsTo_univ _ _)
    have he : LocallyLipschitzOn (Ioo a c ×ˢ (extChartAt I α).target)
        (fun z : ℝ × E => e * ψ (z.1, (extChartAt I α).symm z.2)) :=
      (hscale e).locallyLipschitzOn.comp (hψLL α) (mapsTo_univ _ _)
    exact hd.add he
  · exact hdc.add hec
  · exact (tsupport_add (fun z => d * φ₀ z) (fun z => e * ψ z)).trans
      (union_subset hdsupp hesupp)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Geometry.Metric.Distance
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpacePoleEndpointResidualVanishing : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem radial_product_slice_differentiability
    [PreconnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (qref : SmoothRiemannianMetric I M)
    (z : M) {r : ℝ} (hr : 0 < r) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) :
    (∀ t x, DifferentiableAt ℝ (fun s => η s * radialDistanceCutoff qref z r x) t) ∧
      (∀ t, ∀ᵐ x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g t),
        MDifferentiableAt I 𝓘(ℝ)
          (fun y => η t * radialDistanceCutoff qref z r y) x) := by
  refine ⟨fun t x => (hη.differentiable one_ne_zero t).mul_const _, ?_⟩
  intro t
  have hχ : ∀ᵐ x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) (g t),
      MDifferentiableAt I 𝓘(ℝ) (radialDistanceCutoff qref z r) x :=
    ae_iff.mpr (DifferentialGeometry.Analysis.Calculus.Rademacher.riemannianVolumeMeasure_nondiff_null
      (g t) (radialDistanceCutoff qref z r)
      (fun α => RadialCutoff.locallyLipschitzOn_radialDistanceCutoff_comp_extChartAt_symm qref z α hr))
  filter_upwards [hχ] with x hx
  exact hx.const_smul (η t)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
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

local instance instMeasurableSpacePoleEndpointResidualVanishing2 : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth

local instance instTopologicalSpacePoleEndpointResidualVanishing : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
local instance instMeasurableSpacePoleEndpointResidualVanishing3 : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local instance instMeasurableSpacePoleEndpointResidualVanishing4 : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_residual_eq_zero_of_radial_cutoff_limit
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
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
    (hlog : ∀ (x : P.M) (W : Set E), IsOpen W → IsCompact (closure W) →
      closure W ⊆ (extChartAt I x).target →
      ∀ v : ℝ × E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ Ioo a c ×ˢ W → (∀ z, 0 ≤ v z) →
      let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
      let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
      let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let ρ := fun z => chartDensity (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
      0 ≤ ∫ z, ρ z *
        (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
            ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * v z +
          B z (d z) (fderiv ℝ (fun y => v (z.1, y)) z.2))
        ∂(volume : Measure ℝ).prod (modelHaar (E := E)))
    {a' c' : ℝ} (haa : a < a') (hac : a' ≤ c') (hcc : c' < c)
    (ψ : ℝ × P.M → ℝ)
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M))
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηsupp : tsupport η ⊆ Ioo a' c') (hηnonneg : ∀ t, 0 ≤ η t)
    (hηone : ∀ z ∈ tsupport ψ, η z.1 = 1)
    (qref : SmoothRiemannianMetric I P.M) (hqref : RiemannianMetricComplete qref)
    (zref : P.M) {ι : Type*} {l : Filter ι} [l.NeBot]
    {radii : ι → ℝ} (hradii : Tendsto radii l atTop)
    (hcutoff :
      let g := fun t : ℝ => co.gInf (1 - t)
      let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
      Tendsto (fun i => ∫ t in Ioc a' c', ∫ x,
        density (t, x) *
          (deriv (fun s => η s * radialDistanceCutoff qref zref (radii i) x) t +
            (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
              (gradientFun (g t)
                (fun y => η t * radialDistanceCutoff qref zref (radii i) y) x))
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) l (𝓝 0)) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t) (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
      Integrable (fun t => ∫ x, residual t x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
        (volume.restrict (Ioc a' c')) ∧
      (∫ t in Ioc a' c', ∫ x, residual t x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) = 0 := by
  classical
  let _ : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace I P.M
  let _ : T2Space (TangentBundle I P.M) := inferInstance
  let g := fun t : ℝ => co.gInf (1 - t)
  let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  let X : (t : ℝ) → (x : P.M) → TangentSpace I x :=
    fun t x => gradientFun (g t) (fun y => ell (y, t)) x
  let μ : Measure ℝ := volume.restrict (Ioc a' c')
  let ν := fun t => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)
  let residual := fun (v : ℝ × P.M → ℝ) (t : ℝ) (x : P.M) => density (t, x) *
    (deriv (fun s => v (s, x)) t +
      (g t).inner x (X t x) (gradientFun (g t) (fun y => v (t, y)) x))
  let L := fun v : ℝ × P.M → ℝ => ∫ t, ∫ x, residual v t x ∂ν t ∂μ
  let χ := fun (i : ι) (z : ℝ × P.M) =>
    η z.1 * radialDistanceCutoff qref zref (radii i) z.2
  have hψint := co.integrable_poleEndpoint_redDensity_limit_residual_of_contMDiff
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
    kappa hF p ha hbase rho hrho ell hconv haa hcc ψ hψ hψc hψsupp
  change (∀ᵐ t ∂μ, Integrable (residual ψ t) (ν t)) ∧
    Integrable (fun t => ∫ x, residual ψ t x ∂ν t) μ at hψint
  refine ⟨hψint.1, hψint.2, ?_⟩
  change L ψ = 0
  have hψt : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t, DifferentiableAt ℝ (fun s => ψ (s, x)) t := by
    exact ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      ((contMDiff_iff_contDiff.mp
        (hψ.comp (contMDiff_id.prodMk contMDiff_const))).differentiable
          one_ne_zero).differentiableAt
  have hψx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
      MDifferentiableAt I 𝓘(ℝ) (fun y => ψ (t, y)) x := by
    exact ae_of_all μ fun t => ae_of_all (ν t) fun x =>
      (hψ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt one_ne_zero
  have hpos : ∀ᶠ i in l, 0 < radii i := hradii.eventually (eventually_gt_atTop 0)
  obtain ⟨C, _, hdom⟩ := RadialCutoff.exists_eventually_abs_le_mul_radialDistanceCutoff qref zref
    hψ.continuous hψc hηnonneg hηone hradii
  have hscaledLimit : Tendsto (fun i => C * L (χ i)) l (𝓝 0) := by
    simpa only [mul_zero] using hcutoff.const_mul C
  have hbounds : ∀ᶠ i in l, -(C * L (χ i)) ≤ L ψ ∧ L ψ ≤ C * L (χ i) := by
    filter_upwards [hpos, hdom] with i hi hdi
    have hχdata := radial_test_data qref hqref zref hi (a := a) (c := c) hη hηc hηsupp
    have hχint := co.integrable_poleEndpoint_redDensity_limit_residual
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
      kappa hF p ha hbase rho hrho ell hconv haa hcc (χ i)
      hχdata.1 hχdata.2.1 hχdata.2.2
    change (∀ᵐ t ∂μ, Integrable (residual (χ i) t) (ν t)) ∧
      Integrable (fun t => ∫ x, residual (χ i) t x ∂ν t) μ at hχint
    have hχt : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
        DifferentiableAt ℝ (fun s => χ i (s, x)) t :=
      ae_of_all μ fun t => ae_of_all (ν t) fun x => by
        change DifferentiableAt ℝ
          (fun s => η s * radialDistanceCutoff qref zref (radii i) x) t
        exact (hη.differentiable one_ne_zero t).mul_const _
    have hχx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
        MDifferentiableAt I 𝓘(ℝ) (fun y => χ i (t, y)) x :=
      ae_of_all μ fun t => (radial_product_slice_differentiability g qref zref hi hη).2 t
    have hlinear (d e : ℝ) : L (d • χ i + e • ψ) = d * L (χ i) + e * L ψ := by
      have hd := Analysis.Parabolic.WeakEquation.integrable_and_integral_integral_parabolic_test_residual_const_mul
        μ ν g density X d hχint.1 hχint.2
      have he := Analysis.Parabolic.WeakEquation.integrable_and_integral_integral_parabolic_test_residual_const_mul
        μ ν g density X e hψint.1 hψint.2
      have hdt : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
          DifferentiableAt ℝ (fun s => (d • χ i) (s, x)) t := by
        filter_upwards [hχt] with t ht
        filter_upwards [ht] with x hx
        exact hx.const_mul d
      have het : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
          DifferentiableAt ℝ (fun s => (e • ψ) (s, x)) t := by
        filter_upwards [hψt] with t ht
        filter_upwards [ht] with x hx
        exact hx.const_mul e
      have hdx : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
          MDifferentiableAt I 𝓘(ℝ) (fun y => (d • χ i) (t, y)) x := by
        filter_upwards [hχx] with t ht
        filter_upwards [ht] with x hx
        exact hx.const_smul d
      have hex : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν t,
          MDifferentiableAt I 𝓘(ℝ) (fun y => (e • ψ) (t, y)) x := by
        filter_upwards [hψx] with t ht
        filter_upwards [ht] with x hx
        exact hx.const_smul e
      have hadd := Analysis.Parabolic.WeakEquation.integrable_and_integral_integral_parabolic_test_residual_add
        μ ν g density X hdt het hdx hex hd.1 he.1 hd.2.1 he.2.1
      exact hadd.2.2.trans (congrArg₂ (fun x y : ℝ => x + y) hd.2.2 he.2.2)
    have hnonneg (e : ℝ) (he : ∀ q, 0 ≤ C * χ i q + e * ψ q) :
        0 ≤ C * L (χ i) + e * L ψ := by
      have hdata := signed_radial_test_data qref hqref zref hi C e (a := a) (c := c)
        hη hηc hηsupp hψ hψc hψsupp
      have hp :=
        co.integral_poleEndpoint_redDensity_limit_subsolution_of_chart_logarithmic_inequality
        F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
        hcomplete hboundary kappa hF p ha hbase rho hrho ell hconv hlog
        haa hac hcc (C • χ i + e • ψ) hdata.1 hdata.2.1 hdata.2.2 he
      have hpzero : 0 ≤ L (C • χ i + e • ψ) := hp.2.2
      rw [hlinear C e] at hpzero
      exact hpzero
    have hplus := hnonneg 1 (fun q => by
      have hb := (abs_le.mp (hdi q)).1
      dsimp only [χ]
      linarith)
    have hminus := hnonneg (-1) (fun q => by
      have hb := (abs_le.mp (hdi q)).2
      dsimp only [χ]
      linarith)
    constructor <;> linarith
  exact le_antisymm
    (ge_of_tendsto hscaledLimit (hbounds.mono fun _ hi => hi.2))
    (le_of_tendsto (by simpa only [neg_zero] using hscaledLimit.neg)
      (hbounds.mono fun _ hi => hi.1))

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

end PoleEndpointResidualVanishing

section PoleEndpointConstantMassResidual

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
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

local instance instMeasurableSpacePoleEndpointConstantMassResidual : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth

local instance instTopologicalSpacePoleEndpointConstantMassResidual : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
local instance instMeasurableSpacePoleEndpointConstantMassResidual2 : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local instance instMeasurableSpacePoleEndpointConstantMassResidual3 : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_residual_eq_zero_of_const_mass
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {a c A : ℝ} (ha : 1 < a)
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop)
    (ell : P.M × ℝ → ℝ)
    (hagree : ∀ (y : P.M) (t : ℝ) (ht : 1 ≤ t), ell (y, t) = ellC (y, ⟨t, ht⟩))
    (hlog : ∀ (x : P.M) (W : Set E), IsOpen W → IsCompact (closure W) →
      closure W ⊆ (extChartAt I x).target →
      ∀ v : ℝ × E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ Ioo a c ×ˢ W → (∀ z, 0 ≤ v z) →
      let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
      let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
      let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let ρ := fun z => chartDensity (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
      0 ≤ ∫ z, ρ z *
        (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
            ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * v z +
          B z (d z) (fderiv ℝ (fun y => v (z.1, y)) z.2))
        ∂(volume : Measure ℝ).prod (modelHaar (E := E)))
    {a' c' : ℝ} (haa : a < a') (hac : a' ≤ c') (hcc : c' < c)
    (hcompleteOn : ∀ t ∈ Icc a' c', Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (m : ℝ)
    (hmass : ∀ᵐ s : Ioo a' c', (∫ y,
      Real.exp (-ellC (y, (⟨(s : ℝ), (ha.le.trans haa.le).trans s.property.1.le⟩ : Ici (1 : ℝ))) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) = m)
    (ψ : ℝ × P.M → ℝ)
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M)) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t) (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
      Integrable (fun t => ∫ x, residual t x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
        (volume.restrict (Ioc a' c')) ∧
      (∫ t in Ioc a' c', ∫ x, residual t x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) = 0 := by
  have ha' : 1 ≤ a' := ha.le.trans haa.le
  have hbaseSelected : ∀ᶠ k in atTop,
      redLength ((U).term (phi (co.φ k))).S 0 p (q (phi (co.φ k))) 1 ≤ A :=
    Eventually.of_forall fun k => hbase (phi (co.φ k))
  have hconvPointwise : ∀ y : P.M, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (psi k)))).S 0 p
        (Phi.map (co.φ (psi k)) y) t) atTop (𝓝 (ell (y, t))) := by
    intro y t ht
    have htOne : 1 ≤ t := ha.le.trans ht.1
    have hpt := hconv.tendstoLocallyUniformlyOn.tendsto_at
      (mem_univ (y, (⟨t, htOne⟩ : Ici (1 : ℝ))))
    rw [hagree y t htOne]
    exact hpt
  have hK : IsCompact (Prod.fst '' tsupport ψ) := hψc.image continuous_fst
  have hKac : Prod.fst '' tsupport ψ ⊆ Ioo a' c' := by
    rintro t ⟨q, hq, rfl⟩
    exact (hψsupp hq).1
  obtain ⟨η, hη, hηc, hηone, hηsupp, hηrange⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hK isOpen_Ioo hKac
  have hηC1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hηnonneg : ∀ t, 0 ≤ η t := fun t => (hηrange ⟨t, rfl⟩).1
  have hηoneOn : ∀ z ∈ tsupport ψ, η z.1 = 1 :=
    fun z hz => hηone.self_of_nhdsSet ⟨z, hz, rfl⟩
  let radii : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hradii : Tendsto radii atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ =>
      (show (n : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_right zero_le_one))
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hqref : RiemannianMetricComplete (co.gInf (1 - a')) :=
    ⟨hcompleteOn a' ⟨le_rfl, hac⟩⟩
  have hagreeOn (s : Ioo a' c') (y : P.M) :
      ell (y, (s : ℝ)) = ellC (y, ⟨(s : ℝ), ha'.trans s.property.1.le⟩) :=
    hagree y s (ha'.trans s.property.1.le)
  have hcutoff := co.tendsto_integral_poleEndpoint_radialDistanceCutoff_residual_of_const_mass (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi kappa hF p hbase psi hpsi ellC hconv
    ha' hac hcompleteOn ell hagreeOn m hmass P.basepoint η hηC1 hηsupp hradii
  exact co.integral_poleEndpoint_redDensity_limit_residual_eq_zero_of_radial_cutoff_limit
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
    hcomplete hboundary kappa hF p ha hbaseSelected psi hpsi.tendsto_atTop
    ell hconvPointwise hlog haa hac hcc ψ hψ hψc hψsupp
    η hηC1 hηc hηsupp hηnonneg hηoneOn (co.gInf (1 - a')) hqref P.basepoint
    hradii hcutoff.1

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

end PoleEndpointConstantMassResidual

section PoleEndpointSourceResidual

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Distance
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instTopologicalSpacePoleEndpointSourceResidual : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointSourceResidual : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointSourceResidual : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_residual_eq_zero_of_ancient_of_contMDiff
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (hb : b < 0) {kappa0 : ℝ}
    (hAncient : IsAncientKappaSolution kappa0 F)
    (p : F.M) {a c A : ℝ} (ha : 1 < a)
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop)
    (ell : P.M × ℝ → ℝ)
    (hagree : ∀ (y : P.M) (t : ℝ) (ht : 1 ≤ t), ell (y, t) = ellC (y, ⟨t, ht⟩))
    {a' c' : ℝ} (haa : a < a') (hac : a' ≤ c') (hcc : c' < c)
    (hcompleteOn : ∀ t ∈ Icc a' c', Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (ψ : ℝ × P.M → ℝ)
    (hψ : ContMDiff ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ (univ : Set P.M)) :
    let g := fun t : ℝ => co.gInf (1 - t)
    let density := fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let residual := fun (t : ℝ) (x : P.M) => density (t, x) *
      (deriv (fun s => ψ (s, x)) t +
        (g t).inner x (gradientFun (g t) (fun y => ell (y, t)) x)
          (gradientFun (g t) (fun y => ψ (t, y)) x))
    (∀ᵐ t ∂volume.restrict (Ioc a' c'),
      Integrable (residual t) (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))) ∧
      Integrable (fun t => ∫ x, residual t x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t))
        (volume.restrict (Ioc a' c')) ∧
      (∫ t in Ioc a' c', ∫ x, residual t x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (g t)) = 0 := by
  have ha' : 1 ≤ a' := ha.le.trans haa.le
  have hmono : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0) :=
    hAncient.reducedVolume_antitone_of_regular_base p
      (by simpa only [hAncient.regular_eq, Set.mem_Iio] using hb)
  let m : ℝ := (asymptoticReducedVolume F.S b p).toReal
  have hmass : ∀ᵐ s : Ioo a' c', (∫ y,
      Real.exp (-ellC (y, (⟨(s : ℝ), ha'.trans s.property.1.le⟩ : Ici (1 : ℝ))) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (s : ℝ) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - (s : ℝ)))) = m := by
    apply Eventually.of_forall
    intro s
    exact co.poleEndpoint_real_mass_of_asymptotic_source_limit
      F hcar hreg b hbmem tau q hsigma Phi kappa hF p hbase hmono hescape hphi
      psi hpsi ellC hconv ha' hcompleteOn ⟨s.property.1.le, s.property.2.le⟩
  have hbaseSelected : ∀ᶠ k in atTop,
      redLength ((U).term (phi (co.φ k))).S 0 p (q (phi (co.φ k))) 1 ≤ A :=
    Eventually.of_forall fun k => hbase (phi (co.φ k))
  have hconvPointwise : ∀ y : P.M, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (psi k)))).S 0 p
        (Phi.map (co.φ (psi k)) y) t) atTop (𝓝 (ell (y, t))) := by
    intro y t ht
    have htOne : 1 ≤ t := ha.le.trans ht.1
    have hpt := hconv.tendstoLocallyUniformlyOn.tendsto_at
      (mem_univ (y, (⟨t, htOne⟩ : Ici (1 : ℝ))))
    rw [hagree y t htOne]
    exact hpt
  have hlog : ∀ (x : P.M) (W : Set E), IsOpen W → IsCompact (closure W) →
      closure W ⊆ (extChartAt I x).target →
      ∀ v : ℝ × E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
        tsupport v ⊆ Ioo a c ×ˢ W → (∀ z, 0 ≤ v z) →
      let f := fun z : ℝ × E => ell ((extChartAt I x).symm z.2, z.1)
      let d := fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
      let B := fun z => chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let ρ := fun z => chartDensity (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
      let S := fun z => metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
      0 ≤ ∫ z, ρ z *
        (((1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z +
            ((Module.finrank ℝ E : ℝ) - f z) / (2 * z.1)) * v z +
          B z (d z) (fderiv ℝ (fun y => v (z.1, y)) z.2))
        ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
    intro x W hW hWc hWt v hv hvc hvs hvn
    have hv2 : ContDiff ℝ 2 v := hv.of_le (by decide)
    have hp := Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_and_integral_poleEndpoint_logarithmic_nonneg_of_isCompact_closure
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
      hb hAncient kappa hF p ha hbaseSelected psi hpsi.tendsto_atTop ell hconvPointwise
      x hW hWc hWt v hv2 hvc hvs hvn
    exact hp.2
  exact co.integral_poleEndpoint_redDensity_limit_residual_eq_zero_of_const_mass
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
    hcomplete hboundary kappa hF p ha hbase psi hpsi ellC hconv ell hagree hlog
    haa hac hcc hcompleteOn m hmass ψ hψ hψc hψsupp

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

end PoleEndpointSourceResidual

end
