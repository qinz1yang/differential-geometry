module

public import DifferentialGeometry.Analysis.Calculus.Derivative.IntrinsicLimit
public import DifferentialGeometry.Analysis.Convex.CenteredUpperSupport
public import DifferentialGeometry.Analysis.Integration.Lp.CovectorConvergence
public import DifferentialGeometry.Geometry.Coordinates.Calculus.SpatialDerivative
public import DifferentialGeometry.Geometry.Curve.Reparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCostContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointGradientResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointMinimizerCapture
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointSpatialDerivativeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointUpperSupport
public import DifferentialGeometry.Geometry.Geodesic.LocalSegment
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

section PoleEndpointGeodesicSemiconcavity

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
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

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace FlowMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_sub_quadratic_on_time_interval
    (Φ : Compactness.Foundations.PointedCGHMaps (I := I) Y P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily (I := I) Φ) (hsrc : Compactness.Fields.SourceIsSigmaCompact Φ)
    {δ T : ℝ} (hδ : 1 < δ)
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Φ R bf hsrc (1 - T) (-(δ - 1) / 2))
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (Y).D co.gInf)
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J K : Set P.M} (hK : IsCompact K) (hJK : J ⊆ K)
    {B W : ℝ}
    (hcost : ∀ᶠ k in atTop, ∀ t ∈ Icc δ T, ∀ y ∈ J,
      @redLength E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p
        (Φ.map (co.φ k) y) t ≤ W)
    (hcapture : ∀ᶠ k in atTop, ∀ t ∈ Icc δ T, ∀ y ∈ J,
      ∀ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
      @IsLRegularizedGeodesicOn E _ _ _ H _ I _ F.M F.topology F.charted F.smooth F.t2
        ((U).term (phi (co.φ k))).S (U).D 0 alpha (Ioc 0 (Real.sqrt t)) →
      alpha 0 = p → alpha (Real.sqrt t) = Φ.map (co.φ k) y →
      @lRegularizedAction E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 alpha 0 (Real.sqrt t) =
        @lCost E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p (Φ.map (co.φ k) y) t →
      alpha '' Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt t / 2))
        (Real.sqrt t) ⊆ Φ.map (co.φ k) '' K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T, ∀ (beta : ℝ → P.M) (a b : ℝ),
      (∀ r ∈ Icc a b, IsGeodesicAt R beta r) → MapsTo beta (Icc a b) J →
      (∀ r ∈ Icc a b, Real.sqrt (R.inner (beta r)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r)) ≤ B) →
      ConcaveOn ℝ (Icc a b)
        (fun r ↦ @redLength E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p
          (Φ.map (co.φ k) (beta r)) t - D / 2 * r ^ 2) := by
  obtain ⟨D, hD, n₁, hsupport⟩ :=
    Compactness.Fields.FlowMetricConvergenceData.exists_eventually_poleEndpoint_redLength_upper_support_on_time_interval_of_geodesic_capture
      F hcar hreg b hbmem tau q hsigma Φ R bf hsrc hδ co hG hboundary
        kappa hF p hK hJK hcost hcapture
  obtain ⟨m, hm⟩ := Φ.source_subset hK
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.mp
    (co.strictMono.tendsto_atTop.eventually (eventually_ge_atTop m))
  refine ⟨D, hD, max n₁ n₂, ?_⟩
  intro k hk t htau beta a b hbeta hbetaJ hspeed
  have hk₁ : n₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : n₂ ≤ k := (le_max_right _ _).trans hk
  have hsource : K ⊆ Φ.source (co.φ k) := hm (co.φ k) (hn₂ k hk₂)
  apply DifferentialGeometry.Analysis.concaveOn_sub_quadratic_of_centered_upper_support
    (convex_Icc a b)
  · apply (continuous_redLength_of_ancient ((U).term (phi (co.φ k)))
      (hF (phi (co.φ k))) p ((zero_lt_one.trans hδ).trans_le htau.1)).comp_continuousOn
    intro r hr
    have hmap := (Φ.partialDiffeomorph (co.φ k)).isLocalDiffeomorphAt I I ∞
      (hsource (hJK (hbetaJ hr)))
    exact (hmap.contMDiffAt.continuousAt.comp (hbeta r hr).continuousAt).continuousWithinAt
  · intro x hx
    have hxi : x ∈ Icc a b := interior_subset hx
    let gamma : ℝ → P.M := fun r ↦ beta (r + x)
    have hgamma : IsGeodesicAt R gamma 0 := by
      simpa only [sub_self] using
        DifferentialGeometry.Geometry.isGeodesicAt_comp_add (hbeta x hxi) x
    have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma 0 = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta x := by
      have hdiff := (DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt
        (hbeta x hxi)).mdifferentiableAt (by simp)
      have hh := DifferentialGeometry.Geometry.mfderiv_comp_add_apply_one
        (I := I) (γ := beta) 0 x (by simpa only [zero_add] using hdiff)
      unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity
      rw [zero_add] at hh
      exact hh
    have hgammaSpeed : Real.sqrt (R.inner (gamma 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma 0)) ≤ B := by
      rw [hvel]
      change Real.sqrt (R.inner (beta (0 + x))
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta x) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta x)) ≤ B
      rw [zero_add]
      exact hspeed x hxi
    obtain ⟨ψ, hψ, htouch, hupper, hsecond⟩ := hsupport k hk₁ t htau gamma hgamma
      (by simpa only [gamma, zero_add] using hbetaJ hxi) hgammaSpeed
    refine ⟨ψ, hψ.contDiffAt, ?_, ?_, hsecond⟩
    · simpa only [gamma, zero_add] using htouch
    · filter_upwards [hupper] with r hr
      simpa only [gamma, add_comm] using hr

end FlowMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointGeodesicSemiconcavity

section HalfLinePoleEndpointSemiconcavity

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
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

local instance instTopologicalSpaceHalfLinePoleEndpointSemiconcavity : TopologicalSpace F.M := F.topology
local instance instChartedSpaceHalfLinePoleEndpointSemiconcavity : ChartedSpace H F.M := F.charted
local instance instIsManifoldHalfLinePoleEndpointSemiconcavity : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

open Compactness.Fields.FlowMetricConvergenceData renaming
  exists_eventually_concaveOn_poleEndpoint_redLength_sub_quadratic_on_time_interval →
    flow_semiconcavity in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_sub_quadratic_on_time_interval
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {δ T A B : ℝ}
    (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T,
      ∀ (beta : ℝ → P.M) (a b : ℝ),
      (∀ r ∈ Icc a b, IsGeodesicAt R beta r) → MapsTo beta (Icc a b) J →
      (∀ r ∈ Icc a b, Real.sqrt (R.inner (beta r)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r)) ≤ B) →
      ConcaveOn ℝ (Icc a b)
        (fun r ↦ redLength ((U).term (phi (co.φ k))).S 0 p
          (Phi.map (co.φ k) (beta r)) t - D / 2 * r ^ 2) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨m, hm⟩ := exists_nat_gt T
  have hsub : Icc (1 - T) (-(δ - 1) / 2) ⊆ Icc (-(m : ℝ)) 0 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  let coW : Compactness.Fields.FlowMetricConvergenceData Phi R bf hsrc (1 - T) (-(δ - 1) / 2) :=
    Compactness.Fields.FlowMetricConvergenceData.restrict Phi
      (Compactness.Fields.Open.HalfLineMetricConvergenceData.atWindow Phi co m) hsub
  have hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (Y).D co.gInf :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.metricSmooth (htgt := htgt) (Φ := Phi) co rfl (fun _ hx ↦ hx)
  obtain ⟨W, _hW, hcost⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_poleEndpoint_redLength_le_on_compact_time_interval (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ
        (zero_lt_one.trans hδ) hbase
  obtain ⟨K, hK, hJK, hcapture⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_compact_eventual_poleEndpoint_minimizer_capture_of_basepoint_bound (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co hcomplete kappa hF p hJ hδ hbase
  exact
    flow_semiconcavity
      F hcar hreg b hbmem tau q hsigma Phi R bf hsrc hδ coW hG hboundary
      kappa hF p hK hJK (hcost.mono fun _ hk t ht y hy ↦ hk y hy t ht) hcapture

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end HalfLinePoleEndpointSemiconcavity

section PoleEndpointDirectionalDerivativeConvergence

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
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

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_mvfderiv_poleEndpoint_redLength_along_of_geodesic
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi)
    (R : SmoothRiemannianMetric I P.M) (hR : RiemannianMetricComplete R)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete
      ({ P with metric := co.gInf 0 } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold I))
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {δ T A B : ℝ}
    (hδ : 1 < δ)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0
      p (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (lag : ℕ → ℝ) (hlag : ∀ᶠ k in atTop, lag k ∈ Icc δ T)
    (beta : ℝ → P.M) {a c r : ℝ} (hr : r ∈ interior (Icc a c))
    (hbeta : ∀ s ∈ Icc a c, IsGeodesicAt R beta s)
    (hbetaJ : MapsTo beta (Icc a c) J)
    (hspeed : ∀ s ∈ Icc a c, Real.sqrt (R.inner (beta s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta s)) ≤ B)
    (f : P.M → ℝ)
    (hlim : ∀ s ∈ Icc a c, Tendsto
      (fun k ↦ redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) (beta s)) (lag k)) atTop (𝓝 (f (beta s))))
    (hsourceDiff : ∀ᶠ k in atTop, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y ↦ redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) (lag k)) (beta r))
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (beta r)) :
    Tendsto (fun k ↦ mvfderiv (I := I)
        (fun y ↦ redLength ((U).term (phi (co.φ (rho k)))).S 0 p
          (Phi.map (co.φ (rho k)) y) (lag k)) (beta r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r))
      atTop (𝓝 (mvfderiv (I := I) f (beta r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r))) := by
  obtain ⟨D, _hD, n, hconcave⟩ :
      ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ t ∈ Icc δ T,
        ∀ (beta : ℝ → P.M) (a b : ℝ),
        (∀ r ∈ Icc a b, IsGeodesicAt R beta r) → MapsTo beta (Icc a b) J →
        (∀ r ∈ Icc a b, Real.sqrt (R.inner (beta r)
          (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r)) ≤ B) →
        ConcaveOn ℝ (Icc a b)
          (fun r ↦ redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) (beta r)) t - D / 2 * r ^ 2) := by
    exact Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_concaveOn_poleEndpoint_redLength_sub_quadratic_on_time_interval
      F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
      kappa hF p hJ hδ hbase
  have hconcaveEv : ∀ᶠ k in atTop, ConcaveOn ℝ (Icc a c)
      (fun s ↦ redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) (beta s)) (lag k) - D / 2 * s ^ 2) := by
    filter_upwards [hrho.eventually (eventually_ge_atTop n), hlag] with k hk ht
    exact hconcave (rho k) hk (lag k) ht beta a c hbeta hbetaJ hspeed
  have hbetaDiff : MDifferentiableAt 𝓘(ℝ, ℝ) I beta r :=
    (DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt
      (hbeta r (interior_subset hr))).mdifferentiableAt (by simp)
  exact tendsto_mvfderiv_along_of_concaveOn_sub hr hbetaDiff hconcaveEv hsourceDiff hlim hf
    (by fun_prop)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointDirectionalDerivativeConvergence

section PoleEndpointSpatialDerivativeConvergence

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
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

local instance instMeasurableSpacePoleEndpointSpatialDerivativeConvergence : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_tendsto_fderiv_poleEndpoint_redLength_chart_apply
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
    ∀ᵐ z ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod volume,
      z ∈ W ×ˢ Ioo a c → ∀ v : E,
        Tendsto (fun k =>
          ((fderiv ℝ (fun w : E × ℝ =>
            redLength ((U).term (phi (co.φ (rho k)))).S 0 p
              (Phi.map (co.φ (rho k)) ((extChartAt I x).symm w.1)) w.2) z).comp
                (ContinuousLinearMap.inl ℝ E ℝ)) v) atTop
          (𝓝 (((fderiv ℝ
            (fun w : E × ℝ => ell ((extChartAt I x).symm w.1, w.2)) z).comp
              (ContinuousLinearMap.inl ℝ E ℝ)) v)) := by
  have hsource := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_eventually_differentiableAt_poleEndpoint_redLength_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ (c := c) ha.le hbase x hW hWt hWJ
  have hlimit := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_differentiableAt_poleEndpoint_redLength_limit_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha.le hbase
      rho hrho ell hconv x hW hWt hWJ
  filter_upwards [hsource, hlimit] with z hsz hlz
  intro hz v
  let y := (extChartAt I x).symm z.1
  have hy : y ∈ (chartAt H x).source := by
    simpa only [y, extChartAt_source] using (extChartAt I x).map_target (hWt hz.1)
  have hchart : extChartAt I x y = z.1 := (extChartAt I x).right_inv (hWt hz.1)
  have hseqJoint : ∀ᶠ k in atTop, DifferentiableAt ℝ
      (fun w : E × ℝ => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm w.1)) w.2)
      (extChartAt I x y, z.2) := by
    simpa only [hchart, Prod.eta] using hrho.eventually (hsz hz)
  have hlimJoint : DifferentiableAt ℝ
      (fun w : E × ℝ => ell ((extChartAt I x).symm w.1, w.2))
      (extChartAt I x y, z.2) := by
    simpa only [hchart, Prod.eta] using hlz hz
  have hslice {f : P.M → ℝ → ℝ}
      (hj : DifferentiableAt ℝ (fun w : E × ℝ =>
        f ((extChartAt I x).symm w.1) w.2) (extChartAt I x y, z.2)) :
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun u => f u z.2) y := by
    apply (mdifferentiableAt_iff_source_of_mem_source
      (I := I) (I' := 𝓘(ℝ, ℝ)) (x := x) (x' := y) hy).mpr
    have hspatial := hj.hasFDerivAt.comp (extChartAt I x y)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (extChartAt I x y) z.2)
    exact hspatial.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  let V : Set P.M := (chartAt H x).source ∩ (extChartAt I x) ⁻¹' W
  have hV : IsOpen V := isOpen_extChartAt_preimage x hW
  have hyV : y ∈ V := by
    refine ⟨hy, ?_⟩
    change extChartAt I x y ∈ W
    simpa only [hchart] using hz.1
  have hVJ : V ⊆ J := by
    intro w hw
    have hwSource : w ∈ (extChartAt I x).source := by
      simpa only [extChartAt_source] using hw.1
    have h := hWJ hw.2
    simpa only [(extChartAt I x).left_inv hwSource] using h
  let w := TensorNabla.tangentConstInChart (𝕜 := ℝ) (I := I) x v y
  obtain ⟨beta, eps, heps, hbeta0, hvel, hgeo, hbetaV, _hcompact, hspeed⟩ :=
    Geodesic.exists_geodesic_segment_with_initial_velocity R y w (hV.mem_nhds hyV)
  have hzero : (0 : ℝ) ∈ interior (Icc (-eps) eps) := by
    rw [interior_Icc]
    exact ⟨by linarith, heps⟩
  have hsourceSlice : ∀ᶠ k in atTop, MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun u => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) u) z.2) (beta 0) := by
    filter_upwards [hseqJoint] with k hk
    rw [hbeta0]
    exact hslice hk
  have hlimitSlice : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun u => ell (u, z.2)) (beta 0) := by
    rw [hbeta0]
    exact hslice (f := fun u t => ell (u, t)) hlimJoint
  have hdir := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_mvfderiv_poleEndpoint_redLength_along_of_geodesic
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho (fun _ => z.2)
    (Eventually.of_forall fun _ => ⟨hz.2.1.le, hz.2.2.le⟩) beta hzero hgeo
    (fun s hs => hVJ (hbetaV hs)) hspeed (fun u => ell (u, z.2))
    (fun s hs => hconv (beta s) (hVJ (hbetaV hs)) z.2 ⟨hz.2.1.le, hz.2.2.le⟩)
    hsourceSlice hlimitSlice
  have htransport (f : P.M → ℝ) :
      mvfderiv (I := I) f (beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity beta 0) = mvfderiv (I := I) f y w := by
    calc
      _ = mvfderiv (I := I) f (beta 0) (w : E) :=
        congrArg (mvfderiv (I := I) f (beta 0)) hvel
      _ = _ := congrArg (fun a : P.M => mvfderiv (I := I) f a (w : E)) hbeta0
  have hdir' : Tendsto (fun k => mvfderiv (I := I)
      (fun u => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) u) z.2) y w) atTop
      (𝓝 (mvfderiv (I := I) (fun u => ell (u, z.2)) y w)) := by
    simpa only [htransport] using hdir
  have h := DifferentialGeometry.tendsto_fderiv_chart_comp_inl_apply
    (F := fun k u t => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) u) t)
    (f := fun u t => ell (u, t)) (x := x) (p := y) (t := z.2)
    hy hseqJoint hlimJoint v hdir'
  simpa only [hchart, Prod.eta] using h

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointSpatialDerivativeConvergence

section PoleEndpointSpatialDerivativeLpConvergence

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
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

local instance instMeasurableSpacePoleEndpointSpatialDerivativeLpConvergence : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_tendsto_toLp_fderiv_poleEndpoint_redLength_chart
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
    (pExp : ℝ≥0∞) [Fact (1 ≤ pExp)] (hpExp : pExp ≠ (⊤ : ℝ≥0∞)) :
    let μ :=
      ((DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
        (volume : Measure ℝ)).restrict (K ×ˢ Icc a' c')
    let d : ℕ → E × ℝ → E →L[ℝ] ℝ := fun k z =>
      (fderiv ℝ (fun w : E × ℝ => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm w.1)) w.2) z).comp
          (ContinuousLinearMap.inl ℝ E ℝ)
    let d₀ : E × ℝ → E →L[ℝ] ℝ := fun z =>
      (fderiv ℝ (fun w : E × ℝ => ell ((extChartAt I x).symm w.1, w.2)) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    ∃ N : ℕ, ∃ hd : ∀ k, MemLp (d (k + N)) pExp μ, ∃ hd₀ : MemLp d₀ pExp μ,
      Tendsto (fun k => (hd k).toLp (d (k + N))) atTop (𝓝 (hd₀.toLp d₀)) := by
  let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod (volume : Measure ℝ)
  let μ := ν.restrict (K ×ˢ Icc a' c')
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hK.prod isCompact_Icc).measure_ne_top
  let d : ℕ → E × ℝ → E →L[ℝ] ℝ := fun k z =>
    (fderiv ℝ (fun w : E × ℝ => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
      (Phi.map (co.φ (rho k)) ((extChartAt I x).symm w.1)) w.2) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
  let d₀ : E × ℝ → E →L[ℝ] ℝ := fun z =>
    (fderiv ℝ (fun w : E × ℝ => ell ((extChartAt I x).symm w.1, w.2)) z).comp
      (ContinuousLinearMap.inl ℝ E ℝ)
  have ha' : 1 ≤ a' := (ha.trans haa).le
  have hinterval : Icc a' c' ⊆ Icc a c := fun _ ht =>
    ⟨haa.le.trans ht.1, ht.2.trans hcc.le⟩
  have hmem : ∀ᶠ k in atTop, MemLp (d k) pExp μ := by
    exact hrho.eventually (Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_memLp_fderiv_poleEndpoint_redLength_chart (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha' hbase
      x hW hK hKW hWt hWJ ν pExp)
  have hmem₀ : MemLp d₀ pExp μ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.memLp_fderiv_poleEndpoint_redLength_limit_chart (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ ha' hbase
      rho hrho ell (fun y hy t ht => hconv y hy t (hinterval ht))
      x hW hK hKW hWt hWJ ν pExp
  obtain ⟨B, _hB, hbound⟩ := Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_norm_fderiv_poleEndpoint_redLength_chart_le (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hF p hJ (c := c') ha' hbase
    x hW hK hKW hWt hWJ
  have hbound' : ∀ᶠ k in atTop, ∀ᵐ z ∂μ, ‖d k z‖ ≤ B := by
    filter_upwards [hrho.eventually hbound] with k hk
    filter_upwards [ae_restrict_mem (hK.measurableSet.prod measurableSet_Icc)] with z hz
    exact hk z.1 hz.1 z.2 hz.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmem.and hbound')
  let hd : ∀ k, MemLp (d (k + N)) pExp μ := fun k =>
    (hN (k + N) (Nat.le_add_left N k)).1
  refine ⟨N, hd, hmem₀, ?_⟩
  apply MemLp.tendsto_toLp_of_ae_tendsto_apply_of_ae_norm_le hpExp
    (fun k => d (k + N)) d₀ hd hmem₀
    (fun k => (hN (k + N) (Nat.le_add_left N k)).2)
  have hae := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_tendsto_fderiv_poleEndpoint_redLength_chart_apply
    F hcar hreg b hbmem tau q hsigma Phi R hR bf hsrc htgt co hcomplete hboundary
    kappa hF p hJ ha hbase rho hrho ell hconv x hW hWt hWJ
  filter_upwards [ae_restrict_of_ae hae,
    ae_restrict_mem (hK.measurableSet.prod measurableSet_Icc)] with z hz hzs
  intro v
  exact (hz ⟨hKW hzs.1, haa.trans_le hzs.2.1, hzs.2.2.trans_lt hcc⟩ v).comp
    (tendsto_add_atTop_nat N)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointSpatialDerivativeLpConvergence
