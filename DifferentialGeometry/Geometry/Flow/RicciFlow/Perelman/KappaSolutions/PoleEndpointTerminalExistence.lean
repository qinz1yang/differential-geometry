module

public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Topology.Separation.Regular
public import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
public import DifferentialGeometry.Analysis.Sobolev.Chart.CompactSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointChartSourceResidual
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Topology.Order.CompactSupportInterval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityRegularity
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.NormalizedDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineWeakHeatPotential
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointLimitCompleteness
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import Mathlib.MeasureTheory.Measure.OpenPos
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineGradientCoefficients
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointHamiltonJacobiTimeChart
public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import DifferentialGeometry.Topology.Manifold.CompactChartNeighborhood
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.PotentialCongruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineRicciSoliton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.ExponentialDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointTerminalFirstDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointTerminalHessian
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChartEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleReducedLengthTerminalHamiltonJacobi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointTerminalMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import Mathlib.Tactic.Choose
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthCompactness

@[expose] public section

noncomputable section

open Set _root_.Manifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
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

local instance instMeasurableSpacePoleEndpointChartResidualSupport : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth

local instance instTopologicalSpacePoleEndpointChartResidualSupport : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
local instance instMeasurableSpacePoleEndpointChartResidualSupport2 : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local instance instMeasurableSpacePoleEndpointChartResidualSupport3 : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_chart_residual_eq_zero_on_interval_of_ancient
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
    (x : P.M) (ψ : ℝ × E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioo a' c' ×ˢ interior (extChartAt I x).target) :
    let f : ℝ × E → ℝ := fun z => ell ((extChartAt I x).symm z.2, z.1)
    let u : ℝ × E → ℝ := fun z => Real.exp (-f z -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    (∫ z in Ioo a' c' ×ˢ interior (extChartAt I x).target,
      chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2) * u z *
        (deriv (fun t => ψ (t, z.2)) z.1 +
          chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
            (fderiv ℝ (fun y => f (z.1, y)) z.2)
            (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
      ∂(volume : Measure ℝ).prod (modelHaar (E := E))) = 0 := by
  intro f u
  obtain ⟨Ω, hΩ, hΩc, hΩt, hψΩ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.exists_isOpen_chart_domain_containing_tsupport x hψc hψsupp
  let W : Set E := (toEuclidean (E := E)) ⁻¹' Ω
  let r : ℝ × E → ℝ := fun z =>
    chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2) * u z *
      (deriv (fun t => ψ (t, z.2)) z.1 +
        chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
          (fderiv ℝ (fun y => f (z.1, y)) z.2)
          (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
  have hrzero {z : ℝ × E} (hz : z ∉ tsupport ψ) : r z = 0 := by
    obtain ⟨ht, hx⟩ := DifferentialGeometry.Analysis.time_spatial_derivatives_eq_zero_of_notMem_tsupport ψ hz
    simp only [r, ht, hx, map_zero, zero_add, mul_zero]
  have hzero := co.integral_poleEndpoint_redDensity_limit_chart_residual_eq_zero_of_ancient
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
      hcomplete hboundary kappa hF hb hAncient p ha hbase hescape hphi
      psi hpsi ellC hconv ell hagree haa hac hcc hcompleteOn x hΩ hΩc hΩt
      ψ hψ hψc hψΩ
  calc
    (∫ z in Ioo a' c' ×ˢ interior (extChartAt I x).target,
        r z ∂(volume : Measure ℝ).prod (modelHaar (E := E))) =
        ∫ z, r z ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact hrzero fun h => hz (hψsupp h)
    _ = ∫ z, r z ∂(volume.restrict (Ioc a' c')).prod
        ((modelHaar (E := E)).restrict W) := by
      apply integral_eq_integral_restrict_prod_of_support
      intro z hz
      apply hrzero
      intro hs
      exact hz ⟨⟨(hψΩ hs).1.1, (hψΩ hs).1.2.le⟩, (hψΩ hs).2⟩
    _ = 0 := hzero

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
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

local instance instMeasurableSpacePoleEndpointChartGlobalResidual : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted Compactness.Foundations.PointedFlowData.smooth

local instance instTopologicalSpacePoleEndpointChartGlobalResidual : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2
local instance instMeasurableSpacePoleEndpointChartGlobalResidual2 : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local instance instMeasurableSpacePoleEndpointChartGlobalResidual3 : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace HalfLineMetricConvergenceData

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_chart_residual_eq_zero_on_Ioi_of_ancient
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
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop)
    (ell : P.M × ℝ → ℝ)
    (hagree : ∀ (y : P.M) (t : ℝ) (ht : 1 ≤ t), ell (y, t) = ellC (y, ⟨t, ht⟩))
    (hcompleteOn : ∀ t ∈ Ioi (1 : ℝ), Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (x : P.M) (ψ : ℝ × E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ)
    (hψsupp : tsupport ψ ⊆ Ioi (1 : ℝ) ×ˢ interior (extChartAt I x).target) :
    let f : ℝ × E → ℝ := fun z => ell ((extChartAt I x).symm z.2, z.1)
    let u : ℝ × E → ℝ := fun z => Real.exp (-f z -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    (∫ z in Ioi (1 : ℝ) ×ˢ interior (extChartAt I x).target,
      chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2) * u z *
        (deriv (fun t => ψ (t, z.2)) z.1 +
          chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
            (fderiv ℝ (fun y => f (z.1, y)) z.2)
            (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
      ∂(volume : Measure ℝ).prod (modelHaar (E := E))) = 0 := by
  intro f u
  obtain ⟨a, a', c', c, ha, haa, hac, hcc, hψtime⟩ :=
    DifferentialGeometry.Topology.exists_nested_Ioo_of_hasCompactSupport hψc hψsupp
  let r : ℝ × E → ℝ := fun z =>
    chartDensity (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2) * u z *
      (deriv (fun t => ψ (t, z.2)) z.1 +
        chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
          (fderiv ℝ (fun y => f (z.1, y)) z.2)
          (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
  have hrzero {z : ℝ × E} (hz : z ∉ tsupport ψ) : r z = 0 := by
    obtain ⟨ht, hx⟩ := DifferentialGeometry.Analysis.time_spatial_derivatives_eq_zero_of_notMem_tsupport ψ hz
    simp only [r, ht, hx, map_zero, zero_add, mul_zero]
  have hzero :=
    co.integral_poleEndpoint_redDensity_limit_chart_residual_eq_zero_on_interval_of_ancient
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
        hcomplete hboundary kappa hF hb hAncient p ha hbase hescape hphi
        psi hpsi ellC hconv ell hagree haa hac hcc
        (fun t ht => hcompleteOn t ((ha.trans haa).trans_le ht.1))
        x ψ hψ hψc hψtime
  calc
    (∫ z in Ioi (1 : ℝ) ×ˢ interior (extChartAt I x).target,
        r z ∂(volume : Measure ℝ).prod (modelHaar (E := E))) =
        ∫ z, r z ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact hrzero fun h => hz (hψsupp h)
    _ = ∫ z in Ioo a' c' ×ˢ interior (extChartAt I x).target,
        r z ∂(volume : Measure ℝ).prod (modelHaar (E := E)) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact hrzero fun h => hz (hψtime h)
    _ = 0 := hzero

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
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
local instance instTopologicalSpacePoleEndpointDensityAncientSmoothness : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointDensityAncientSmoothness : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointDensityAncientSmoothness : IsManifold I ∞ F.M := F.smooth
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

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.contMDiffOn_poleEndpoint_redDensity_limit_of_ancient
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
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop)
    (ell : P.M × ℝ → ℝ)
    (hagree : ∀ (y : P.M) (t : ℝ) (ht : 1 ≤ t), ell (y, t) = ellC (y, ⟨t, ht⟩))
    (hcompleteOn : ∀ t ∈ Ioi (1 : ℝ), Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)))
      (Ioi (1 : ℝ) ×ˢ (univ : Set P.M)) := by
  have hbaseSelected : ∀ᶠ k in atTop,
      redLength ((U).term (phi (co.φ k))).S 0 p (q (phi (co.φ k))) 1 ≤ A :=
    Eventually.of_forall fun k => hbase (phi (co.φ k))
  apply Compactness.Fields.Open.HalfLineMetricConvergenceData.contMDiffOn_poleEndpoint_redDensity_limit_of_chartResidual_eq_zero (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p
    hbaseSelected psi hpsi ellC hconv ell hagree
  intro x Ω hΩ hΩc hΩt a c ha hac
  let a₀ := (1 + a) / 2
  let c₀ := c + 1
  have ha₀ : 1 < a₀ := by dsimp [a₀]; linarith
  have haa : a₀ < a := by dsimp [a₀]; linarith
  have hcc : c < c₀ := by dsimp [c₀]; linarith
  have hcompleteWindow : ∀ t ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) :=
    fun t ht => hcompleteOn t (ha.trans_le ht.1)
  intro f u ψ hψ hψc hψsupp
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.integral_poleEndpoint_redDensity_limit_chart_residual_eq_zero_of_ancient
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
      hcomplete hboundary kappa hF hb hAncient p ha₀ hbase hescape hphi
      psi hpsi ellC hconv ell hagree haa hac.le hcc hcompleteWindow
      x hΩ hΩc hΩt ψ hψ hψc hψsupp

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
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
local instance instTopologicalSpaceSource : TopologicalSpace F.M := F.topology
local instance instChartedSpaceSource : ChartedSpace H F.M := F.charted
local instance instIsManifoldSource : IsManifold I ∞ F.M := F.smooth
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

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.isHeatPotOn_poleEndpoint_redDensity_limit_of_ancient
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
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop)
    (ell : P.M × ℝ → ℝ)
    (hagree : ∀ (y : P.M) (t : ℝ) (ht : 1 ≤ t), ell (y, t) = ellC (y, ⟨t, ht⟩))
    (Dsol : Analysis.TimeInterval.RealTimeInterval) (hcarrier : Dsol.carrier ⊆ Ioi (1 : ℝ)) :
    let u : ℝ → P.M → ℝ := fun t x => Real.exp (-ell (x, t) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log t -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
    let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := P.M) ℝ :=
      { metric := fun t => co.gInf (1 - t)
        connection := fun t => leviCivitaConnection (I := I) (co.gInf (1 - t))
        metricCompatible := fun t =>
          leviCivitaConnection_isMetricCompatible (I := I) (co.gInf (1 - t)) }
    IsHeatPotOn Dsol G (fun t x => -metricScalarAt (co.gInf (1 - t)) x) u := by
  intro u G
  have hcompleteOn : ∀ t ∈ Ioi (1 : ℝ), Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - t) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)) := by
    intro t ht
    exact Compactness.Fields.Open.HalfLineMetricConvergenceData.metric_complete_poleEndpoint_limit_time_sub_of_ancient
      F hcar hreg b hbmem tau q hsigma Phi R co hAncient hcomplete ht.le
  have hu := Compactness.Fields.Open.HalfLineMetricConvergenceData.contMDiffOn_poleEndpoint_redDensity_limit_of_ancient
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
    hcomplete hboundary kappa hF hb hAncient p hbase hescape hphi
    psi hpsi ellC hconv ell hagree hcompleteOn
  let Dg := Analysis.TimeInterval.RealTimeInterval.openInfinite (1 : ℝ) 2 (by norm_num)
  have hYreg : Iio 0 ⊆ (Y).D.regular := fun _ ht => ht
  have hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) Dg (fun t => co.gInf (1 - t)) :=
    co.metric_smooth_time_sub (htgt := htgt) (Φ := Phi) hYreg 1 (fun _ ht => ht)
  apply co.isHeatPotOn_time_sub_of_chart_weighted_weak_equation (htgt := htgt)
    (μ := (volume : Measure ℝ).prod (modelHaar (E := E))) Phi hYreg 1 Dsol
      isOpen_Ioi Subset.rfl hcarrier u hu
  intro α φ hφ hφc hφs
  apply chart_weighted_weak_equation_of_normalized_exponential_residual_eq_zero
    (μ := (volume : Measure ℝ).prod (modelHaar (E := E))) hg isOpen_Ioi
    (show Ioi (1 : ℝ) ⊆ Dg.regular from Subset.rfl)
    (fun t ht => show 0 < t from zero_lt_one.trans (show 1 < t from ht))
    ell (Module.finrank ℝ E) hu α φ hφ hφc hφs
  exact co.integral_poleEndpoint_redDensity_limit_chart_residual_eq_zero_on_Ioi_of_ancient
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt
    hcomplete hboundary kappa hF hb hAncient p hbase hescape hphi
    psi hpsi ellC hconv ell hagree hcompleteOn α φ hφ hφc hφs

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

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

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Compactness.Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
  {φ : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem continuousOn_halfLine_hamilton_jacobi_residual
    (Phi : Compactness.Foundations.PointedCGHMaps X P φ) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hYreg : Iio (0 : ℝ) ⊆ X.D.regular) {a c : ℝ} (ha : 1 < a)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    {f : ℝ × E → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo a c ×ˢ W)) :
    ContinuousOn (fun z : ℝ × E => deriv (fun s => f (s, z.2)) z.1 +
      (1 / 2 : ℝ) * chartGradientBilin (co.gInf (1 - z.1)) x
        ((extChartAt I x).symm z.2)
        (fderiv ℝ (fun y : E => f (z.1, y)) z.2)
        (fderiv ℝ (fun y : E => f (z.1, y)) z.2) -
      (1 / 2 : ℝ) * metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2) +
      f z / (2 * z.1)) (Ioo a c ×ˢ W) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Ω : Set (ℝ × E) := Ioo a c ×ˢ W
  let d : ℝ × E → E →L[ℝ] ℝ :=
    fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
  let B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    fun z => chartGradientBilin (co.gInf (1 - z.1)) x ((extChartAt I x).symm z.2)
  let S : ℝ × E → ℝ := fun z =>
    metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
  let HJ : ℝ × E → ℝ := fun z => deriv (fun s => f (s, z.2)) z.1 +
    (1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z + f z / (2 * z.1)
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hW
  have hfd : ContinuousOn (fderiv ℝ f) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hdiff (z : ℝ × E) (hz : z ∈ Ω) : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by simp) z hz).differentiableAt (hΩ.mem_nhds hz)
  have hd : ContinuousOn d Ω := by
    have hcomp : ContinuousOn
        (fun z : ℝ × E => (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)) Ω :=
      hfd.clm_comp continuousOn_const
    apply hcomp.congr
    intro z hz
    have hspace := ((hdiff z hz).hasFDerivAt.comp z.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)).fderiv
    simpa only [Function.comp_def] using hspace
  have hdt : ContinuousOn (fun z : ℝ × E => deriv (fun s => f (s, z.2)) z.1) Ω := by
    apply (hfd.clm_apply (continuousOn_const (c := (1, (0 : E))))).congr
    intro z hz
    have htime := ((hdiff z hz).hasFDerivAt.comp z.1
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)).hasDerivAt.deriv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using htime
  have hlag (z : ℝ × E) (hz : z ∈ Ω) : 1 - z.1 < 0 :=
    sub_neg.mpr (ha.trans hz.1.1)
  have hshift : ContinuousOn (fun z : ℝ × E => 1 - z.1) Ω :=
    continuousOn_const.sub continuous_fst.continuousOn
  have hB : ContinuousOn B Ω := by
    apply (co.continuousOn_chartGradientBilin (htgt := htgt) (Φ := Phi) hYreg x).comp
      (hshift.prodMk continuous_snd.continuousOn)
    intro z hz
    exact ⟨hlag z hz, hWt hz.2⟩
  have hscalar : ContinuousOn (fun z : ℝ × P.M => metricScalarAt (co.gInf z.1) z.2)
      (Iio (0 : ℝ) ×ˢ univ) :=
    DifferentialGeometry.Geometry.Curvature.scalarCont_of_joint co.gInf (Iio 0)
        (Compactness.Fields.Open.HalfLineMetricConvergenceData.gramSmooth (htgt := htgt) (I := I) (Φ := Phi) co hYreg)
  have hS : ContinuousOn S Ω := by
    have hchart : ContinuousOn (fun z : ℝ × E => (extChartAt I x).symm z.2) Ω :=
      (continuousOn_extChartAt_symm (I := I) x).comp continuous_snd.continuousOn
        (fun z hz => hWt hz.2)
    let ψ : ℝ × E → ℝ × P.M := fun z => (1 - z.1, (extChartAt I x).symm z.2)
    have hψ : ContinuousOn ψ Ω :=
      hshift.prodMk hchart
    have hmaps : MapsTo ψ Ω (Iio (0 : ℝ) ×ˢ (univ : Set P.M)) :=
      fun z hz => ⟨hlag z hz, mem_univ _⟩
    have hcomp := hscalar.comp hψ hmaps
    simpa only [Function.comp_def, ψ, S] using hcomp
  have hBd : ContinuousOn (fun z => B z (d z)) Ω :=
    hB.clm_apply hd
  have hquad : ContinuousOn (fun z => B z (d z) (d z)) Ω :=
    hBd.clm_apply hd
  have hH : ContinuousOn HJ Ω := by
    apply ((hdt.add (hquad.const_mul (1 / 2))).sub (hS.const_mul (1 / 2))).add
    exact hf.continuousOn.div (continuousOn_const.mul continuous_fst.continuousOn)
      (fun z hz => mul_ne_zero two_ne_zero (ne_of_gt ((zero_lt_one.trans ha).trans hz.1.1)))
  exact hH

end Continuity

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopologicalSpacePoleEndpointSmoothHamiltonJacobi : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointSmoothHamiltonJacobi : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointSmoothHamiltonJacobi : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [local instance] covectorNormedAddCommGroup covectorNormedSpace

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_hamilton_jacobi_of_contMDiffOn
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
    (hell : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P.M => ell (z.2, z.1)) (Ioo a c ×ˢ univ)) :
    ∀ t ∈ Ioo a c, ∀ y ∈ W,
      2 * deriv (fun s => ell ((extChartAt I x).symm y, s)) t +
        (co.gInf (1 - t)).inner ((extChartAt I x).symm y)
          (gradientFun (I := I) (co.gInf (1 - t)) (fun z => ell (z, t))
            ((extChartAt I x).symm y))
          (gradientFun (I := I) (co.gInf (1 - t)) (fun z => ell (z, t))
            ((extChartAt I x).symm y)) -
        metricScalarAt (co.gInf (1 - t)) ((extChartAt I x).symm y) +
        ell ((extChartAt I x).symm y, t) / t = 0 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ν := (volume : Measure ℝ).prod (modelHaar (E := E))
  let Ω : Set (ℝ × E) := Ioo a c ×ˢ W
  let f : ℝ × E → ℝ := fun z => ell ((extChartAt I x).symm z.2, z.1)
  let d : ℝ × E → E →L[ℝ] ℝ :=
    fun z => fderiv ℝ (fun y : E => f (z.1, y)) z.2
  let B := fun z : ℝ × E => chartGradientBilin (co.gInf (1 - z.1)) x
    ((extChartAt I x).symm z.2)
  let S := fun z : ℝ × E =>
    metricScalarAt (co.gInf (1 - z.1)) ((extChartAt I x).symm z.2)
  let HJ := fun z : ℝ × E => deriv (fun s => f (s, z.2)) z.1 +
    (1 / 2 : ℝ) * B z (d z) (d z) - (1 / 2 : ℝ) * S z + f z / (2 * z.1)
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hW
  have hYreg : Iio (0 : ℝ) ⊆ (Y).D.regular := by
    intro s hs
    change s ∈ Neck.ancientTimeInterval.regular
    simpa only [Neck.ancientTimeInterval_regular] using hs
  have hf : ContDiffOn ℝ ∞ f Ω := by
    have hchart := DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn_prod
      (I := I) (f := fun t y => ell (y, t)) x hell
    exact hchart.mono (Set.prod_mono Subset.rfl hWt)
  have hH : ContinuousOn HJ Ω :=
    continuousOn_halfLine_hamilton_jacobi_residual (htgt := htgt) Phi co hYreg ha x hW hWt hf
  have hae : ∀ᵐ z ∂ν, z ∈ Ω → HJ z = 0 :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_poleEndpoint_redLength_limit_hamilton_jacobi_time_chart
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
      kappa hF p hJ ha hbase rho hrho ell hconv x hW hWt hWJ
  have hzero : EqOn HJ (fun _ => (0 : ℝ)) Ω :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' hΩ.measurableSet).mpr hae) hΩ hH continuousOn_const
  intro t ht y hy
  have heq := hzero (x := (t, y)) ⟨ht, hy⟩
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => ell (z, t)) :=
    hell.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun z => ⟨ht, mem_univ z⟩)
  have hxsource : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    rw [← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I x).map_target (hWt hy)
  have hgrad := grad_norm_sq_eq_chartGradientBilin (I := I) (co.gInf (1 - t)) x
    (hsmooth.mdifferentiable (by simp) _) hxsource
  rw [(extChartAt I x).right_inv (hWt hy)] at hgrad
  change (co.gInf (1 - t)).inner ((extChartAt I x).symm y)
      (gradientFun (I := I) (co.gInf (1 - t)) (fun z => ell (z, t))
        ((extChartAt I x).symm y))
      (gradientFun (I := I) (co.gInf (1 - t)) (fun z => ell (z, t))
        ((extChartAt I x).symm y)) = B (t, y) (d (t, y)) (d (t, y)) at hgrad
  rw [hgrad]
  dsimp only [HJ, f, S] at heq
  have htne : t ≠ 0 := (lt_trans (zero_lt_one.trans ha) ht.1).ne'
  field_simp [htne] at heq ⊢
  nlinarith

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace _root_.MeasureTheory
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

local instance instTopologicalSpacePoleEndpointHamiltonJacobi : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointHamiltonJacobi : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointHamiltonJacobi : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [local instance] covectorNormedAddCommGroup covectorNormedSpace

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_hamilton_jacobi
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y : P.M, ∀ t ∈ Ioi (1 : ℝ),
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (hell : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P.M => ell (z.2, z.1)) (Ioi (1 : ℝ) ×ˢ univ)) :
    ∀ t ∈ Ioi (1 : ℝ), ∀ x : P.M,
      2 * deriv (fun s => ell (x, s)) t +
        (co.gInf (1 - t)).inner x
          (gradientFun (I := I) (co.gInf (1 - t)) (fun z => ell (z, t)) x)
          (gradientFun (I := I) (co.gInf (1 - t)) (fun z => ell (z, t)) x) -
        metricScalarAt (co.gInf (1 - t)) x + ell (x, t) / t = 0 := by
  intro t ht x
  obtain ⟨a, ha, hat⟩ := exists_between (show (1 : ℝ) < t from ht)
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  obtain ⟨W, hW, hWimage, hWclosure, _, hJ, _, hWJ⟩ :=
    exists_open_extChartAt_image_isCompact_closure (I := I) x
      (isCompact_singleton : IsCompact ({x} : Set P.M))
      (by simpa only [singleton_subset_iff] using hxsrc)
  let J := (extChartAt I x).symm '' closure W
  have hWtarget : W ⊆ (extChartAt I x).target := subset_closure.trans hWclosure
  have hchartx : extChartAt I x x ∈ W := hWimage (mem_image_of_mem _ (mem_singleton x))
  have hlocalconv : ∀ y ∈ J, ∀ s ∈ Icc a (t + 1),
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) s) atTop (𝓝 (ell (y, s))) := by
    intro y _ s hs
    exact hconv y s (ha.trans_le hs.1)
  have hlocalSmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P.M => ell (z.2, z.1)) (Ioo a (t + 1) ×ˢ univ) :=
    hell.mono (Set.prod_mono (fun s hs => ha.trans hs.1) Subset.rfl)
  have heq := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_hamilton_jacobi_of_contMDiffOn
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hlocalconv x hW hWtarget hWJ hlocalSmooth
    t ⟨hat, lt_add_one t⟩ (extChartAt I x x) hchartx
  have hnorm := congrArg (fun z : P.M => (co.gInf (1 - t)).inner z
    (gradientFun (I := I) (co.gInf (1 - t)) (fun w => ell (w, t)) z)
    (gradientFun (I := I) (co.gInf (1 - t)) (fun w => ell (w, t)) z))
    ((extChartAt I x).left_inv hxsrc)
  rw [hnorm] at heq
  simpa only [(extChartAt I x).left_inv hxsrc] using heq

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.MeasureTheory Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Topology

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
local instance PoleEndpointTerminalExistence.instTopologicalSpaceFlow : TopologicalSpace F.M := F.topology
local instance PoleEndpointTerminalExistence.instChartedSpaceFlow : ChartedSpace H F.M := F.charted
local instance PoleEndpointTerminalExistence.instIsManifoldFlow : IsManifold I ∞ F.M := F.smooth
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

namespace HalfLineMetricConvergenceData

open DifferentialGeometry.Analysis.Parabolic

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_gradientRicciSoliton_and_hamiltonNormalized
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
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop)
    (ell : P.M × ℝ → ℝ)
    (hagree : ∀ (y : P.M) (t : ℝ) (ht : 1 ≤ t), ell (y, t) = ellC (y, ⟨t, ht⟩))
    {t : ℝ} (ht : 1 < t) :
    ∃ hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ell (x, t)),
      gradientRicciSoliton (I := I) (co.gInf (1 - t))
        ⟨fun x => ell (x, t), hf⟩ (1 / t) ∧
      hamiltonNormalized (I := I) (co.gInf (1 - t))
        ⟨fun x => ell (x, t), hf⟩ (1 / t) := by
  let Dsol : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.openInfinite 1 t ht
  let u : ℝ → P.M → ℝ := fun r x => Real.exp (-ell (x, r) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log r -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := P.M) ℝ :=
    { metric := fun r => co.gInf (1 - r)
      connection := fun r => leviCivitaConnection (I := I) (co.gInf (1 - r))
      metricCompatible := fun r =>
        leviCivitaConnection_isMetricCompatible (I := I) (co.gInf (1 - r)) }
  have hu : IsHeatPotOn Dsol G (fun r x => -metricScalarAt (co.gInf (1 - r)) x) u :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.isHeatPotOn_poleEndpoint_redDensity_limit_of_ancient
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
      hcomplete hboundary kappa hF hb hAncient p hbase hescape hphi
      psi hpsi ellC hconv ell hagree Dsol Subset.rfl
  have hdensity : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P.M => Real.exp (-ell (z.2, z.1) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log z.1 -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)))
      (Ioi (1 : ℝ) ×ˢ univ) := hu.jointSmooth
  have hell : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P.M => ell (z.2, z.1)) (Ioi (1 : ℝ) ×ˢ univ) :=
    DifferentialGeometry.Analysis.contMDiffOn_of_normalized_exponential
      (Module.finrank ℝ E : ℝ) ell
      (fun r hr => show 0 < r from zero_lt_one.trans (show 1 < r from hr)) hdensity
  have hbaseSelected : ∀ᶠ k in atTop,
      redLength ((U).term (phi (co.φ k))).S 0 p (q (phi (co.φ k))) 1 ≤ A :=
    Eventually.of_forall fun k => hbase (phi (co.φ k))
  have hconvPointwise : ∀ y : P.M, ∀ r ∈ Ioi (1 : ℝ),
      Tendsto (fun k => redLength ((U).term (phi (co.φ (psi k)))).S 0 p
        (Phi.map (co.φ (psi k)) y) r) atTop (𝓝 (ell (y, r))) := by
    intro y r hr
    have hrOne : 1 ≤ r := (show 1 < r from hr).le
    have hpt := hconv.tendstoLocallyUniformlyOn.tendsto_at
      (mem_univ (y, (⟨r, hrOne⟩ : Ici (1 : ℝ))))
    rw [hagree y r hrOne]
    exact hpt
  have hHJ := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_hamilton_jacobi
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
    hcomplete hboundary kappa hF p hbaseSelected psi hpsi.tendsto_atTop
    ell hconvPointwise hell
  have hconjugate : IsHeatPotOn Dsol G
      (fun r x => -metricScalarAt (co.gInf (1 - r)) x)
      (fun r => perelmanDensity (Module.finrank ℝ E) r (fun x => ell (x, r))) := by
    apply hu.congr
    intro r hr x
    have hrpos : 0 < r := zero_lt_one.trans (show 1 < r from hr)
    exact (congrFun (perelmanDensity_eq_exp_log (Module.finrank ℝ E)
      hrpos (fun y => ell (y, r))) x).symm
  have hYreg : Iio 0 ⊆ (Y).D.regular := fun _ hr => hr
  exact co.gradientRicciSoliton_and_hamiltonNormalized_time_sub_of_hamilton_jacobi (htgt := htgt)
    hYreg 1 Dsol (fun r x => ell (x, r)) (show t ∈ Dsol.regular from ht)
    (zero_lt_one.trans ht) ht hconjugate (fun r hr _ x => hHJ r hr x)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Schauder
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointTerminalExistence.instTopologicalSpace : TopologicalSpace F.M := F.topology
local instance PoleEndpointTerminalExistence.instChartedSpace : ChartedSpace H F.M := F.charted
local instance PoleEndpointTerminalExistence.instIsManifold : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "θ" => (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_chart_terminal_derivatives
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A : ℝ}
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc 1 2,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (hsmooth : ∀ n : ℕ, ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, θ n)))
    (hsol : ∀ n : ℕ, gradientRicciSoliton (co.gInf (1 - θ n))
      (⟨fun x => ell (x, θ n), hsmooth n⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / θ n))
    (α : P.M) (center : E) {r rMid rOut : ℝ}
    (hr : r < rMid) (hMid : rMid < rOut)
    (hWt : Metric.closedBall center rOut ⊆ (extChartAt I α).target)
    (hWJ : MapsTo (extChartAt I α).symm (Metric.closedBall center rOut) J) :
    ∀ y ∈ Metric.ball center r,
      DifferentiableAt ℝ (fun w : E => ell ((extChartAt I α).symm w, 1)) y ∧
      DifferentiableAt ℝ (fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, 1))) y ∧
      ∀ i j : Fin (Module.finrank ℝ E),
        fderiv ℝ (fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, 1))) y
          (chartModelBasis E i) (chartModelBasis E j) =
        (1 / 2 : ℝ) * DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf 0) α i j y -
          chartRicciTensor (co.gInf 0) α i j y +
          ∑ k : Fin (Module.finrank ℝ E), Connection.ChartBridge.Christoffel.chartChristoffel (co.gInf 0) α i j k y *
            fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, 1)) y
              (chartModelBasis E k) := by
  obtain ⟨hd, hgrad⟩ := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_chart_terminal_fderiv (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ hbase
      rho hrho ell hconv hsmooth hsol α center hr hMid hWt hWJ
  have hWK : Metric.ball center r ⊆ Metric.closedBall center rOut := by
    intro y hy
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).trans (hr.trans hMid)).le
  have hsecond := co.poleEndpoint_chart_hessian_of_gradient_convergence (htgt := htgt) Phi
    (by rfl : (Y).D.carrier = Iic 0) (by intro t ht; exact ht)
    ell hsmooth hsol α (isCompact_closedBall center rOut) hWt Metric.isOpen_ball hWK hgrad
  intro y hy
  exact ⟨hd y (Metric.mem_ball.mpr ((Metric.mem_ball.mp hy).trans hr)), hsecond y hy⟩

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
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

local instance instTopologicalSpacePoleEndpointTerminalSoliton : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointTerminalSoliton : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointTerminalSoliton : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "θ" => (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_exists_terminal_gradientRicciSoliton
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma) P phi)
    (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i)
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ᶠ k in atTop, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term (phi (co.φ k))).S
      0 p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y : P.M, ∀ t ∈ Icc 1 2,
      Tendsto (fun k => redLength
        ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term
          (phi (co.φ (rho k)))).S 0 p (Phi.map (co.φ (rho k)) y) t)
        atTop (𝓝 (ell (y, t))))
    (hsmooth : ∀ n : ℕ, ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, θ n)))
    (hsol : ∀ n : ℕ, gradientRicciSoliton (co.gInf (1 - θ n))
      (⟨fun x => ell (x, θ n), hsmooth n⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / θ n))
    : ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, 1)),
      gradientRicciSoliton (co.gInf 0)
        (⟨fun x => ell (x, 1), hf⟩ : C^∞⟮I, P.M; ℝ⟯) 1 := by
  classical
  apply exists_gradientRicciSoliton_of_local_chart_equation
    (co.gInf 0) (fun x => ell (x, 1)) 1
  intro α
  let center : E := extChartAt I α α
  obtain ⟨rOut, hrOut, hWt⟩ := Metric.mem_nhds_iff.mp
    (extChartAt_target_mem_nhds (I := I) α)
  let a : ℝ := rOut / 4
  have ha : 0 < a := by dsimp only [a]; positivity
  have hclosed : Metric.closedBall center (3 * a) ⊆ (extChartAt I α).target := by
    intro y hy
    apply hWt
    exact (Metric.mem_closedBall.mp hy).trans_lt (by dsimp only [a]; linarith)
  let J : Set P.M := (extChartAt I α).symm '' Metric.closedBall center (3 * a)
  have hJ : IsCompact J := (isCompact_closedBall center (3 * a)).image_of_continuousOn
    ((continuousOn_extChartAt_symm (I := I) α).mono hclosed)
  have hmaps : MapsTo (extChartAt I α).symm (Metric.closedBall center (3 * a)) J :=
    fun y hy => ⟨y, hy, rfl⟩
  have hderiv := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_chart_terminal_derivatives (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ hbase
    rho hrho ell (fun y _ t ht => hconv y t ht) hsmooth hsol α center
    (r := a) (rMid := 2 * a) (rOut := 3 * a)
    (by linarith) (by linarith) hclosed hmaps
  refine ⟨Metric.ball center a, Metric.isOpen_ball, Metric.mem_ball_self ha, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact hclosed (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).le.trans
      (by linarith)))
  · exact fun y hy => (hderiv y hy).1.differentiableWithinAt
  · exact fun y hy => (hderiv y hy).2.1.differentiableWithinAt
  · exact fun y hy => (hderiv y hy).2.2

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter _root_.Manifold Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointTerminalExistence.PoleEndpointTerminalNormalization.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointTerminalNormalization : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointTerminalNormalization : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointTerminalExistence.PoleEndpointTerminalNormalization.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointTerminalExistence.PoleEndpointTerminalNormalization.instT2SpaceM_2 : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "θ" => (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_exists_terminal_normalized_soliton
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma) P phi)
    (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i)
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A)
    (hmono : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0))
    (psi : ℕ → ℕ) (hpsi : StrictMono psi)
    (hescape : Tendsto (fun k => tau (phi (co.φ (psi k))) + b) atTop atTop)
    (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term
          (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    (hsmooth : ∀ t : ℝ, ∀ ht : 1 < t,
      ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, ⟨t, ht.le⟩)))
    (hsol : ∀ t : ℝ, ∀ ht : 1 < t, gradientRicciSoliton (co.gInf (1 - t))
      (⟨fun x => ell (x, ⟨t, ht.le⟩), hsmooth t ht⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / t))
    (hnormal : ∀ t : ℝ, ∀ ht : 1 < t, ∀ x : P.M,
      metricScalarAt (co.gInf (1 - t)) x +
        normGradSqFun (co.gInf (1 - t)) (fun x => ell (x, ⟨t, ht.le⟩)) x =
          (1 / t) * ell (x, ⟨t, ht.le⟩)) :
    ∃ hf₁ : ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)),
    let f₁ : C^∞⟮I, P.M; ℝ⟯ := ⟨fun x => ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩), hf₁⟩
    gradientRicciSoliton (co.gInf 0) f₁ 1 ∧
      hamiltonNormalized (co.gInf 0) f₁ 1 ∧
      IsHamiltonNormalizedPotential (co.gInf 0) f₁ ∧
      normalizedShrinkerMass (co.gInf 0) f₁ = asymptoticReducedVolume F.S b p := by
  let ellExt : P.M × ℝ → ℝ :=
    fun z => ell (z.1, ⟨max 1 z.2, (le_max_left (1 : ℝ) z.2)⟩)
  have hext (x : P.M) (t : ℝ) (ht : 1 ≤ t) :
      ellExt (x, t) = ell (x, ⟨t, ht⟩) := by
    simp only [ellExt, max_eq_right ht]
  have hθ (n : ℕ) : 1 < θ n := by
    change 1 < 1 + 1 / ((n : ℝ) + 1)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hslice (n : ℕ) : (fun x => ellExt (x, θ n)) =
      (fun x => ell (x, ⟨θ n, (hθ n).le⟩)) := by
    funext x
    exact hext x (θ n) (hθ n).le
  have hsmoothExt (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (fun x => ellExt (x, θ n)) := by
    rw [hslice n]
    exact hsmooth (θ n) (hθ n)
  have hsolExt (n : ℕ) : gradientRicciSoliton (co.gInf (1 - θ n))
      (⟨fun x => ellExt (x, θ n), hsmoothExt n⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / θ n) := by
    have heq : (⟨fun x => ellExt (x, θ n), hsmoothExt n⟩ : C^∞⟮I, P.M; ℝ⟯) =
        ⟨fun x => ell (x, ⟨θ n, (hθ n).le⟩), hsmooth (θ n) (hθ n)⟩ := by
      ext x
      exact hext x (θ n) (hθ n).le
    rw [heq]
    exact hsol (θ n) (hθ n)
  have hconvExt : ∀ x : P.M, ∀ t ∈ Icc (1 : ℝ) 2,
      Tendsto (fun k => redLength
        ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term
          (phi (co.φ (psi k)))).S 0 p
        (Phi.map (co.φ (psi k)) x) t) atTop (𝓝 (ellExt (x, t))) := by
    intro x t ht
    rw [hext x t ht.1]
    have hpoint := (tendstoLocallyUniformlyOn_univ.mpr hconv).tendsto_at
      (a := (x, (⟨t, ht.1⟩ : Ici (1 : ℝ)))) (mem_univ _)
    exact hpoint
  obtain ⟨hfExt, hsolTerminal⟩ := Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_exists_terminal_gradientRicciSoliton (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p
      (Eventually.of_forall fun k => hbase (phi (co.φ k)))
      psi hpsi.tendsto_atTop ellExt hconvExt hsmoothExt hsolExt
  have hf₁ : ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)) := by
    simpa only [ellExt, max_self] using hfExt
  have hbundle : (⟨fun x => ellExt (x, 1), hfExt⟩ : C^∞⟮I, P.M; ℝ⟯) =
      ⟨fun x => ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩), hf₁⟩ := by
    ext x
    exact hext x 1 le_rfl
  rw [hbundle] at hsolTerminal
  have hterminal := Compactness.Fields.Open.HalfLineMetricConvergenceData.pole_redLength_limit_terminal_hamilton_jacobi (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p
      (Eventually.of_forall fun k => hbase (phi (co.φ k)))
      psi hpsi.tendsto_atTop ellExt hconvExt hsmoothExt hsolExt
      (by
        intro n x
        rw [hslice n, hext x (θ n) (hθ n).le]
        exact hnormal (θ n) (hθ n) x)
  have hterminal₁ : ∀ x : P.M, metricScalarAt (co.gInf 0) x +
      normGradSqFun (co.gInf 0) (fun x => ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)) x =
        ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩) := by
    intro x
    simpa only [ellExt, max_self] using hterminal x
  refine ⟨hf₁, ?_⟩
  dsimp only
  refine ⟨hsolTerminal, ?_, ?_, ?_⟩
  · intro x
    change metricScalarAt (co.gInf 0) x +
      normGradSqFun (co.gInf 0) (fun y => ell (y, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)) x =
        1 * ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)
    simpa only [one_mul] using hterminal₁ x
  · intro x
    change metricScalarAt (co.gInf 0) x +
      (co.gInf 0).inner x
        (gradientFun (co.gInf 0) (fun y => ell (y, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)) x)
        (gradientFun (co.gInf 0) (fun y => ell (y, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)) x) =
      ell (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)
    simpa only [Connection.gradient_eq_gradFun, normGradSqFun_def] using hterminal₁ x
  · exact Compactness.Fields.Open.HalfLineMetricConvergenceData.normalizedShrinkerMass_poleEndpoint_redLength_limit_eq_asymptoticReducedVolume
      F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase hmono
      psi hpsi hescape ell hconv hcomplete

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointTerminalExistence.PoleEndpointAncientTerminalNormalization.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointAncientTerminalNormalization : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointAncientTerminalNormalization : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointTerminalExistence.PoleEndpointAncientTerminalNormalization.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointTerminalExistence.PoleEndpointAncientTerminalNormalization.instT2SpaceM_2 : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

namespace HalfLineMetricConvergenceData

private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_exists_terminal_normalized_soliton_of_ancient
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma) P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i)
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (hb : b < 0) {kappa0 : ℝ} (hAncient : IsAncientKappaSolution kappa0 F)
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ellC : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term
          (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop) :
    ∃ hf₁ : ContMDiff I 𝓘(ℝ) ∞ (fun x => ellC (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)),
    let f₁ : C^∞⟮I, P.M; ℝ⟯ := ⟨fun x => ellC (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩), hf₁⟩
    gradientRicciSoliton (co.gInf 0) f₁ 1 ∧
      hamiltonNormalized (co.gInf 0) f₁ 1 ∧
      IsHamiltonNormalizedPotential (co.gInf 0) f₁ ∧
      normalizedShrinkerMass (co.gInf 0) f₁ = asymptoticReducedVolume F.S b p := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _, x, hx⟩ := hAncient.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) x (by decide : 0 < 4) (F.S.rm04 t x) hx⟩
  let ell : P.M × ℝ → ℝ :=
    fun z => ellC (z.1, ⟨max 1 z.2, (le_max_left (1 : ℝ) z.2)⟩)
  have hagree (y : P.M) (t : ℝ) (ht : 1 ≤ t) :
      ell (y, t) = ellC (y, ⟨t, ht⟩) := by
    simp only [ell, max_eq_right ht]
  have hinterior (t : ℝ) (ht : 1 < t) :
      ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun x => ellC (x, ⟨t, ht.le⟩)),
        gradientRicciSoliton (co.gInf (1 - t))
          (⟨fun x => ellC (x, ⟨t, ht.le⟩), hf⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / t) ∧
        hamiltonNormalized (co.gInf (1 - t))
          (⟨fun x => ellC (x, ⟨t, ht.le⟩), hf⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / t) := by
    obtain ⟨hf, hsol, hnormal⟩ :=
      Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_gradientRicciSoliton_and_hamiltonNormalized
        F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
        hcomplete hboundary kappa hF hb hAncient p hbase hescape hphi
        psi hpsi ellC hconv ell hagree ht
    have hslice : (fun x => ell (x, t)) = (fun x => ellC (x, ⟨t, ht.le⟩)) := by
      funext x
      exact hagree x t ht.le
    have hf' : ContMDiff I 𝓘(ℝ) ∞ (fun x => ellC (x, ⟨t, ht.le⟩)) := by
      rwa [hslice] at hf
    have hbundle : (⟨fun x => ell (x, t), hf⟩ : C^∞⟮I, P.M; ℝ⟯) =
        ⟨fun x => ellC (x, ⟨t, ht.le⟩), hf'⟩ := by
      ext x
      exact hagree x t ht.le
    rw [hbundle] at hsol hnormal
    exact ⟨hf', hsol, hnormal⟩
  choose hsmooth hsol hnormal using hinterior
  have hmono : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0) :=
    hAncient.reducedVolume_antitone_of_regular_base p (by
      rw [hreg]
      exact hb)
  have hindex : Tendsto (fun k => phi (co.φ (psi k))) atTop atTop :=
    hphi.tendsto_atTop.comp (co.strictMono.tendsto_atTop.comp hpsi.tendsto_atTop)
  have htau := hescape.comp hindex
  have hselected : Tendsto (fun k => tau (phi (co.φ (psi k))) + b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [htau.eventually_ge_atTop (C - b)] with k hk
    exact sub_le_iff_le_add.mp hk
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_exists_terminal_normalized_soliton (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hbase hmono
      psi hpsi hselected ellC hconv hcomplete hsmooth hsol
      (fun t ht x => by
        simpa only [normGradSqFun_def, ContMDiffMap.coeFn_mk] using hnormal t ht x)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointTerminalExistence.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointTerminalExistence : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointTerminalExistence : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointTerminalExistence.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointTerminalExistence.instT2SpaceM_2 : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_poleEndpoint_terminal_normalized_soliton_of_ancient
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps
      (poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma) P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i)
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (hb : b < 0) {kappa0 : ℝ} (hAncient : IsAncientKappaSolution kappa0 F)
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A)
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi) :
    ∃ (psi : ℕ → ℕ) (ellC : C(P.M × Ici (1 : ℝ), ℝ)), StrictMono psi ∧
      TendstoLocallyUniformly
        (fun k (z : P.M × Ici (1 : ℝ)) =>
          redLength ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term
            (phi (co.φ (psi k)))).S 0 p
            (Phi.map (co.φ (psi k)) z.1) z.2) ellC atTop ∧
      ∃ hf₁ : ContMDiff I 𝓘(ℝ) ∞ (fun x => ellC (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩)),
      let f₁ : C^∞⟮I, P.M; ℝ⟯ :=
        ⟨fun x => ellC (x, ⟨1, (le_rfl : (1 : ℝ) ≤ 1)⟩), hf₁⟩
      gradientRicciSoliton (co.gInf 0) f₁ 1 ∧
        hamiltonNormalized (co.gInf 0) f₁ 1 ∧
        IsHamiltonNormalizedPotential (co.gInf 0) f₁ ∧
        normalizedShrinkerMass (co.gInf 0) f₁ = asymptoticReducedVolume F.S b p := by
  obtain ⟨psi, ellC, hpsi, hconv⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_subseq_tendstoLocallyUniformly_poleEndpoint_redLength (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p
      (Eventually.of_forall fun k => hbase (phi (co.φ k)))
  refine ⟨psi, ellC, hpsi, hconv, ?_⟩
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_exists_terminal_normalized_soliton_of_ancient
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co
    hcomplete hboundary kappa hF hb hAncient p hbase hescape hphi psi hpsi ellC hconv

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
