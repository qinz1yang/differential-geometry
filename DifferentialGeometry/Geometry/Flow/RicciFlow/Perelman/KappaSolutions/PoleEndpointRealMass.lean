module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointAsymptoticMass

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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

attribute [local instance] Compactness.Foundations.PointedFlowData.topology
local instance instChartedSpacePoleEndpointRealMass : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointRealMass : IsManifold I ∞ F.M := F.smooth
attribute [local instance] Compactness.Foundations.PointedFlowData.sigmaCompact Compactness.Foundations.PointedFlowData.t2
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

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_real_mass_of_asymptotic_source_limit
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hmono : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0))
    (hescape : Tendsto tau atTop atTop) (hphi : StrictMono phi)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi)
    (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {a c : ℝ} (ha : 1 ≤ a)
    (hcomplete : ∀ s ∈ Icc a c, Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf (1 - s) } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)))
    {s : ℝ} (hs : s ∈ Icc a c) :
      (∫ y, Real.exp (-ell (y, (⟨s, ha.trans hs.1⟩ : Ici (1 : ℝ))) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) =
      (asymptoticReducedVolume F.S b p).toReal := by
  have hsone : 1 ≤ s := ha.trans hs.1
  have hmass := co.tendsto_poleEndpoint_redVolume_of_redLength
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase
    psi hpsi ell hconv (sub_nonpos.mpr hsone) (hcomplete s hs)
  have htime : 1 - (1 - s) = s := by ring
  have hell : Continuous (fun y : P.M => ell (y, ⟨s, hsone⟩)) :=
    ell.continuous.comp (continuous_id.prodMk continuous_const)
  have hdensity : Continuous (fun y : P.M => Real.exp (-ell (y, ⟨s, hsone⟩) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) :=
    Real.continuous_exp.comp ((hell.neg.sub continuous_const).sub continuous_const)
  have hfi : Integrable (fun y : P.M => Real.exp (-ell (y, ⟨s, hsone⟩) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      (riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) := by
    refine ⟨hdensity.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun y => Real.exp_nonneg _))).2
    simpa only [htime] using hmass.1
  have hL := co.lintegral_poleEndpoint_redDensity_limit_eq_asymptoticReducedVolume
    F hcar hreg b hbmem tau q hsigma Phi kappa hancient p hbase hmono
    hescape hphi psi hpsi ell hconv (t := 1 - s) (by linarith)
    (hcomplete s hs)
  have hlin : (∫⁻ y, ENNReal.ofReal (Real.exp (-ell (y, (⟨s, hsone⟩ : Ici (1 : ℝ))) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log s -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (1 - s))) =
      asymptoticReducedVolume F.S b p := by
    simpa only [htime] using hL
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun y => Real.exp_nonneg _)) hfi.aestronglyMeasurable, hlin]

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end
