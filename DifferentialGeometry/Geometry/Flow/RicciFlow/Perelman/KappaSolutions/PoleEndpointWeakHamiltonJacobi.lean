module

public import DifferentialGeometry.Analysis.Integration.Integral.LipschitzIntegrationByParts
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.GradientPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientHamiltonJacobiEquality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointGradientResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointLipschitz
public import DifferentialGeometry.Geometry.Operator.Gradient.SpacetimeQuadraticForm
public import DifferentialGeometry.Topology.Manifold.ProductDifferentiability
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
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
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local instance instMeasurableSpacePoleEndpointHamiltonJacobiQuadratic : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_ae_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᶠ k in atTop,
      ∀ᵐ z ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod volume,
        z ∈ W ×ˢ Ioo a c →
        let i := phi (co.φ k)
        let v := (extChartAt I x).symm z.1
        let ell := fun w : E × ℝ => redLength ((U).term i).S 0 p
          (Phi.map (co.φ k) ((extChartAt I x).symm w.1)) w.2
        let d := (fderiv ℝ ell z).comp (ContinuousLinearMap.inl ℝ E ℝ)
        fderiv ℝ ell z (0, 1) + (1 / 2 : ℝ) *
          chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ k) (1 - z.2)) x v d d -
          (1 / 2 : ℝ) * ((Y).term i).S.scalar (1 - z.2) (Phi.map (co.φ k) v) +
          ell z / (2 * z.2) = 0 := by
  have hae := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_ae_differentiableAt_poleEndpoint_redLength_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hW hWt hWJ
  have henergy := co.strictMono.tendsto_atTop.eventually
    (Compactness.Fields.eventually_normGradSqFun_gSeqExt_eq_on_compact Phi R bf hsrc hJ)
  obtain ⟨N, hN⟩ := Phi.source_subset hJ
  have hsource : ∀ᶠ k in atTop, J ⊆ Phi.source (co.φ k) :=
    (co.strictMono.tendsto_atTop.eventually (eventually_ge_atTop N)).mono
      fun k hk => hN (co.φ k) hk
  filter_upwards [hae, henergy, hsource] with k hkd hke hksource
  filter_upwards [hkd] with z hdz
  intro hzw
  let i := phi (co.φ k)
  let v := (extChartAt I x).symm z.1
  let y := Phi.map (co.φ k) v
  let L : F.M → ℝ → ℝ := fun w s => redLength ((U).term i).S 0 p w s
  let ell := fun w : E × ℝ => L (Phi.map (co.φ k) ((extChartAt I x).symm w.1)) w.2
  have hcoord : DifferentiableAt ℝ ell z := hdz hzw
  have hpull : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun w : ℝ × P.M => L (Phi.map (co.φ k) w.2) w.1) (z.2, v) :=
    DifferentialGeometry.Topology.Manifold.mdifferentiableAt_prod_of_differentiableAt_chart
      (fun w : ℝ × P.M => L (Phi.map (co.φ k) w.2) w.1)
      x (hWt hzw.1) z.2 hcoord
  have hlocal := (Phi.partialDiffeomorph (co.φ k)).isLocalDiffeomorphAt I I ∞
    (hksource (hWJ hzw.1))
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun w : ℝ × F.M => L w.2 w.1) (z.2, y) :=
    hlocal.mdifferentiableAt_prodMap_of_comp (by simp) z.2 hpull
  have hpos : 0 < z.2 := (zero_lt_one.trans_le ha).trans hzw.2.1
  have hk := ancient_redLength_hamilton_jacobi_eq_of_mdifferentiableAt
    ((U).term i) (hancient i) hpos p y hdiff
  have htime : deriv (L y) z.2 =
      fderiv ℝ ell z (0, 1) := by
    exact (hcoord.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  rw [htime] at hk
  have hslice : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun w => L w z.2) y :=
    hdiff.comp y (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hshift : 1 - z.2 - 1 = -z.2 := by ring
  have hmetric : ((Y).term i).S.metric (1 - z.2) =
      ((U).term i).S.metric (-z.2) :=
    (poleEndpointRescaledFlowSeq_metric_eq_shift
      F hcar hreg b hbmem tau q hsigma i (1 - z.2)).trans
      (congrArg ((U).term i).S.metric hshift)
  have hscalar : ((Y).term i).S.scalar (1 - z.2) y =
      ((U).term i).S.scalar (-z.2) y := by
    exact congrArg (fun g => metricScalarAt g y) hmetric
  have he := hke (1 - z.2) v (hWJ hzw.1)
    (fun w => L w z.2) hslice
  have hv : v ∈ (chartAt H x).source := by
    simpa only [extChartAt_source] using (extChartAt I x).map_target (hWt hzw.1)
  have hchart := normGradSqFun_eq_chartGradientBilin_comp_inl
    (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ k) (1 - z.2))
    (f := fun w s => L (Phi.map (co.φ k) w) s)
    (t := z.2) hv (by
      simpa only [v, (extChartAt I x).right_inv (hWt hzw.1), Prod.mk.eta] using hcoord)
  simp only [v, (extChartAt I x).right_inv (hWt hzw.1), Prod.mk.eta] at hchart
  rw [hmetric] at he
  have heq := hchart.symm.trans he
  dsimp only at hk ⊢
  rw [heq, hscalar]
  exact hk

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_eventually_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᵐ z ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod volume,
      z ∈ W ×ˢ Ioo a c → ∀ᶠ k in atTop,
        let i := phi (co.φ k)
        let v := (extChartAt I x).symm z.1
        let ell := fun w : E × ℝ => redLength ((U).term i).S 0 p
          (Phi.map (co.φ k) ((extChartAt I x).symm w.1)) w.2
        let d := (fderiv ℝ ell z).comp (ContinuousLinearMap.inl ℝ E ℝ)
        fderiv ℝ ell z (0, 1) + (1 / 2 : ℝ) *
          chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ k) (1 - z.2)) x v d d -
          (1 / 2 : ℝ) * ((Y).term i).S.scalar (1 - z.2) (Phi.map (co.φ k) v) +
          ell z / (2 * z.2) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_ae_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
      x hW hWt hWJ)
  have hcommon := ae_all_iff.mpr (fun k : {k : ℕ // N ≤ k} => hN k.1 k.2)
  filter_upwards [hcommon] with z hz
  intro hzw
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hz ⟨k, hk⟩ hzw

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end
end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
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
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local instance instMeasurableSpacePoleEndpointWeakHamiltonJacobi : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_poleEndpoint_redLength_weak_hamilton_jacobi
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    (ψ : E × ℝ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψW : tsupport ψ ⊆ W ×ˢ Ioo a c) :
    ∀ᶠ k in atTop,
      let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
        (volume : Measure ℝ)
      let f := fun z : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) z.2
      let d := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)
      ∫ z, f z * fderiv ℝ ψ z (0, 1) ∂ν =
        ∫ z, ((1 / 2 : ℝ) *
          chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ k) (1 - z.2)) x
            ((extChartAt I x).symm z.1) (d z) (d z) -
          (1 / 2 : ℝ) * ((Y).term (phi (co.φ k))).S.scalar (1 - z.2)
            (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) +
          f z / (2 * z.2)) * ψ z ∂ν := by
  have hlip := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_locallyLipschitzOn_poleEndpoint_redLength_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hWt hWJ
  have hhj := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_ae_poleEndpoint_redLength_hamilton_jacobi_eq_chartGradientBilin (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ (c := c) ha hbase
    x hW hWt hWJ
  filter_upwards [hlip, hhj] with k hkLip hkHJ
  let ν := (DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod
    (volume : Measure ℝ)
  let f := fun z : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
    (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) z.2
  let d := fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let H := fun z => (1 / 2 : ℝ) *
      chartGradientBilin (Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ k) (1 - z.2)) x
        ((extChartAt I x).symm z.1) (d z) (d z) -
      (1 / 2 : ℝ) * ((Y).term (phi (co.φ k))).S.scalar (1 - z.2)
        (Phi.map (co.φ k) ((extChartAt I x).symm z.1)) + f z / (2 * z.2)
  have hf : LocallyLipschitzOn (W ×ˢ Ioo a c) f :=
    hkLip.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hibp := hf.integral_fderiv_mul_eq_neg_mul_fderiv (μ := ν)
    (hW.prod isOpen_Ioo) hψ hψc hψW (0, 1)
  have hnegative : (fun z => fderiv ℝ f z (0, 1) * ψ z) =ᵐ[ν]
      (fun z => -(H z * ψ z)) := by
    filter_upwards [hkHJ] with z hz
    by_cases hψz : ψ z = 0
    · simp only [hψz, mul_zero, neg_zero]
    · have hzw : z ∈ W ×ˢ Ioo a c := hψW (subset_tsupport ψ hψz)
      have heq : fderiv ℝ f z (0, 1) + H z = 0 := by
        have hsource := hz hzw
        dsimp only at hsource
        dsimp only [H, f, d]
        linarith only [hsource]
      have hd : fderiv ℝ f z (0, 1) = -H z := by linarith
      rw [hd, neg_mul]
  change (∫ z, f z * fderiv ℝ ψ z (0, 1) ∂ν) = ∫ z, H z * ψ z ∂ν
  have heq := integral_congr_ae hnegative
  rw [integral_neg] at heq
  linarith

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
