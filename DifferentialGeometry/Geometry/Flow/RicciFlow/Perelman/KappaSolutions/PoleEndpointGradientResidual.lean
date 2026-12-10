module

public import DifferentialGeometry.Analysis.Integration.Integral.SpatialResidual
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.GradientResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointReducedLengthEquicontinuity
public import DifferentialGeometry.Geometry.Metric.ChartLipschitz.Joint

@[expose] public section

section x_descaf_design_111_18

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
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

local instance instMeasurableSpacePoleEndpointJointDifferentiability : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_eventually_differentiableAt_poleEndpoint_redLength_chart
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
        DifferentiableAt ℝ (fun v : E × ℝ =>
          redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2) z := by
  obtain ⟨C, Dt, hC, hDt, hmodulus⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_add_time_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  obtain ⟨N, hN⟩ := eventually_atTop.mp hmodulus
  have hdiff (k : ℕ) :
      ∀ᵐ z ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod volume,
        N ≤ k → z ∈ W ×ˢ Ioo a c →
          DifferentiableAt ℝ (fun v : E × ℝ =>
            redLength ((U).term (phi (co.φ k))).S 0 p
              (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2) z := by
    by_cases hk : N ≤ k
    · have hlip : LocallyLipschitzOn (W ×ˢ Ioo a c)
          (fun v : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2) := by
        apply DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_edist_bound
          R x hWt hWJ (J := Ioo a c)
          (f := fun z : P.M × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) z.1) z.2) hC hDt zero_lt_one
        intro y hy w hw s hs t ht hdist
        simpa only [Real.dist_eq] using hN k hk y hy w hw s ⟨hs.1.le, hs.2.le⟩
          t ⟨ht.1.le, ht.2.le⟩ hdist
      filter_upwards [hlip.ae_differentiableAt_of_isOpen (hW.prod isOpen_Ioo)] with z hz
      exact fun _ hzw => hz hzw
    · exact Filter.Eventually.of_forall fun _ h _ => False.elim (hk h)
  filter_upwards [ae_all_iff.mpr hdiff] with z hz
  intro hzw
  filter_upwards [eventually_ge_atTop N] with k hk
  exact hz k hk hzw

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_differentiableAt_poleEndpoint_redLength_limit_chart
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
    (x : P.M) {W : Set E} (hW : IsOpen W) (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J) :
    ∀ᵐ z ∂(DifferentialGeometry.Analysis.Integration.Measure.Chart.modelHaar (E := E)).prod volume,
      z ∈ W ×ˢ Ioo a c →
        DifferentiableAt ℝ
          (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) z := by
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
  have hlip : LocallyLipschitzOn (W ×ˢ Ioo a c)
      (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) := by
    apply DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_edist_bound
      R x hWt hWJ hC hDt zero_lt_one
    intro y hy w hw s hs t ht hdist
    simpa only [Real.dist_eq] using hlim y hy w hw s ⟨hs.1.le, hs.2.le⟩
      t ⟨ht.1.le, ht.2.le⟩ hdist
  exact hlip.ae_differentiableAt_of_isOpen (hW.prod isOpen_Ioo)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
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

local instance instMeasurableSpacePoleEndpointJointDifferentiabilityTail : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_ae_differentiableAt_poleEndpoint_redLength_chart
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
        DifferentiableAt ℝ (fun v : E × ℝ =>
          redLength ((U).term (phi (co.φ k))).S 0 p
            (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2) z := by
  obtain ⟨C, Dt, hC, hDt, hmodulus⟩ :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_eventually_abs_poleEndpoint_redLength_sub_le_distance_add_time_on_compact (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ
      (c := c) ha hbase
  filter_upwards [hmodulus] with k hk
  have hlip : LocallyLipschitzOn (W ×ˢ Ioo a c)
      (fun v : E × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) ((extChartAt I x).symm v.1)) v.2) := by
    apply DifferentialGeometry.Geometry.Metric.ChartLipschitz.locallyLipschitzOn_chart_prod_of_edist_bound
      R x hWt hWJ (J := Ioo a c)
      (f := fun z : P.M × ℝ => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) z.1) z.2) hC hDt zero_lt_one
    intro y hy w hw s hs t ht hdist
    simpa only [Real.dist_eq] using hk y hy w hw s ⟨hs.1.le, hs.2.le⟩
      t ⟨ht.1.le, ht.2.le⟩ hdist
  exact hlip.ae_differentiableAt_of_isOpen (hW.prod isOpen_Ioo)

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

end x_descaf_design_111_18

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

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
local instance PoleEndpointGradientResidual.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local instance instMeasurableSpacePoleEndpointGradientResidual : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_integral_poleEndpoint_redLength_chart_laplacian_eq_gradient
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p0 : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p0
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (x : P.M) {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c) :
    let μ := modelHaar (E := E)
    let g := fun k s => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - s)
    let l := fun k y s => redLength ((U).term (phi (co.φ (rho k)))).S 0 p0
      (Phi.map (co.φ (rho k)) y) s
    let d := fun k (z : E × ℝ) =>
      (fderiv ℝ (fun v : E × ℝ => l k ((extChartAt I x).symm v.1) v.2) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let r := fun k (p : ℝ × E) =>
      -(1 / 2 : ℝ) *
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
          ((U).term (phi (co.φ (rho k)))).S (-p.1)
          (Phi.map (co.φ (rho k)) ((extChartAt I x).symm p.2)) +
        ((Module.finrank ℝ E : ℝ) - l k ((extChartAt I x).symm p.2) p.1) / (2 * p.1)
    ∀ᶠ k in atTop, ∀ test : ℝ × E → ℝ,
      Differentiable ℝ test → tsupport test ⊆ Icc a' c' ×ˢ K →
      (∫ p : ℝ × E,
        chartDensityOnE (g k p.1) x p.2 *
            ((1 / 2 : ℝ) * normGradSqFun (g k p.1) (fun y => l k y p.1)
              ((extChartAt I x).symm p.2) + r k p) * test p +
          (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            (chartDensityOnE (g k p.1) x p.2 *
              chartInvGramOnE (g k p.1) x ij.1 ij.2 p.2) *
              fderiv ℝ (scalarOnE (I := I) x (fun y => l k y p.1)) p.2
                (chartModelBasis E ij.1) *
              fderiv ℝ test p (0, chartModelBasis E ij.2)) ∂volume.prod μ) =
        ∫ z in K ×ˢ Icc a' c',
          chartDensityOnE (g k z.2) x z.1 *
            (((1 / 2 : ℝ) *
                chartGradientBilin (g k z.2) x ((extChartAt I x).symm z.1)
                  (d k z) (d k z) + r k z.swap) * test z.swap +
              chartGradientBilin (g k z.2) x ((extChartAt I x).symm z.1)
                (d k z) ((fderiv ℝ (fun v : E × ℝ => test v.swap) z).comp
                  (ContinuousLinearMap.inl ℝ E ℝ))) ∂μ.prod volume := by
  dsimp only
  have hdiff := Compactness.Fields.Open.HalfLineMetricConvergenceData.eventually_ae_differentiableAt_poleEndpoint_redLength_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p0 hJ
      (c := c) ha hbase x hW hWt hWJ
  filter_upwards [hrho.eventually hdiff] with k hk
  intro test htest hsupp
  apply Analysis.Parabolic.WeakEquation.integral_chart_laplacian_residual_eq_setIntegral_gradient
    (modelHaar (E := E))
    (fun s => Compactness.Fields.gSeqExt Phi R bf hsrc (co.φ (rho k)) (1 - s))
    x (fun y s => redLength ((U).term (phi (co.φ (rho k)))).S 0 p0
      (Phi.map (co.φ (rho k)) y) s)
    test (1 / 2)
    (fun p : ℝ × E => -(1 / 2 : ℝ) *
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
        ((U).term (phi (co.φ (rho k)))).S (-p.1)
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm p.2)) +
      ((Module.finrank ℝ E : ℝ) - redLength ((U).term (phi (co.φ (rho k)))).S 0 p0
        (Phi.map (co.φ (rho k)) ((extChartAt I x).symm p.2)) p.1) / (2 * p.1))
    hK.measurableSet measurableSet_Icc (hKW.trans hWt) htest hsupp
  filter_upwards [hk] with z hz hmem
  exact hz ⟨hKW hmem.1, lt_of_lt_of_le haa hmem.2.1,
    lt_of_le_of_lt hmem.2.2 hcc⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.integrable_poleEndpoint_logarithmic_residual_iff_and_integral_eq_joint
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p0 : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p0
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p0
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) {W K : Set E} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hWt : W ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm W J)
    {a' c' : ℝ} (haa : a < a') (hcc : c' < c)
    (test : ℝ × E → ℝ) (htest : Differentiable ℝ test)
    (hsupport : tsupport test ⊆ Icc a' c' ×ˢ K) :
    let μ := modelHaar (E := E)
    let f := fun p : ℝ × E => ell ((extChartAt I x).symm p.2, p.1)
    let ds := fun p : ℝ × E => fderiv ℝ (fun y : E => f (p.1, y)) p.2
    let es := fun p : ℝ × E => fderiv ℝ (fun y : E => test (p.1, y)) p.2
    let B := fun p : ℝ × E =>
      chartGradientBilin (co.gInf (1 - p.1)) x ((extChartAt I x).symm p.2)
    let density := fun p : ℝ × E =>
      chartDensity (co.gInf (1 - p.1)) x ((extChartAt I x).symm p.2)
    let scalar := fun p : ℝ × E =>
      metricScalarAt (co.gInf (1 - p.1)) ((extChartAt I x).symm p.2)
    let d := fun z : E × ℝ =>
      (fderiv ℝ (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let e := fun z : E × ℝ =>
      (fderiv ℝ (fun v : E × ℝ => test v.swap) z).comp
        (ContinuousLinearMap.inl ℝ E ℝ)
    let S := fun p => density p *
      (((1 / 2 : ℝ) * B p (ds p) (ds p) - (1 / 2 : ℝ) * scalar p +
        ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1)) * test p + B p (ds p) (es p))
    let Q := fun z => density z.swap *
      (((1 / 2 : ℝ) * B z.swap (d z) (d z) - (1 / 2 : ℝ) * scalar z.swap +
        ((Module.finrank ℝ E : ℝ) - f z.swap) / (2 * z.2)) * test z.swap +
          B z.swap (d z) (e z))
    (Integrable S (volume.prod μ) ↔ IntegrableOn Q (K ×ˢ Icc a' c') (μ.prod volume)) ∧
      (∫ p, S p ∂volume.prod μ) = ∫ z in K ×ˢ Icc a' c', Q z ∂μ.prod volume := by
  have hdiff := Compactness.Fields.Open.HalfLineMetricConvergenceData.ae_differentiableAt_poleEndpoint_redLength_limit_chart (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p0 hJ
      ha hbase rho hrho ell hconv x hW hWt hWJ
  have hsmall : ∀ᵐ z ∂(modelHaar (E := E)).prod (volume : Measure ℝ),
      z ∈ K ×ˢ Icc a' c' → DifferentiableAt ℝ
        (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) z := by
    filter_upwards [hdiff] with z hz hmem
    exact hz ⟨hKW hmem.1, lt_of_lt_of_le haa hmem.2.1,
      lt_of_le_of_lt hmem.2.2 hcc⟩
  have h := Analysis.integrable_spatial_residual_iff_and_integral_eq_joint
    (modelHaar (E := E))
    (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2))
    test (1 / 2)
    (fun p : ℝ × E => chartDensity (co.gInf (1 - p.1)) x ((extChartAt I x).symm p.2))
    (fun p : ℝ × E => -(1 / 2 : ℝ) *
      metricScalarAt (co.gInf (1 - p.1)) ((extChartAt I x).symm p.2) +
      ((Module.finrank ℝ E : ℝ) - ell ((extChartAt I x).symm p.2, p.1)) / (2 * p.1))
    (fun p : ℝ × E =>
      chartGradientBilin (co.gInf (1 - p.1)) x ((extChartAt I x).symm p.2))
    hK.measurableSet measurableSet_Icc htest hsupport hsmall
  simpa only [sub_eq_add_neg, neg_mul, add_assoc, Prod.fst_swap, Prod.snd_swap] using h

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
