module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceMass
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointSelectedMassConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.ParabolicScaling

@[expose] public section

noncomputable section

section ReducedVolumeScaling

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem intrinsicReducedVolume_parabolic
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t0 R T tau : ℝ) (hR : 0 < R)
    (htau : 0 < tau) (p : M) :
    intrinsicReducedVolume (parabolicSolution S t0 R hR)
        (parabolicBackward t0 R T) p (R * tau) =
      intrinsicReducedVolume S T p tau := by
  rw [← normalizedShrinkerMass_backward_slice_eq_intrinsicReducedVolume
    _ _ _ (mul_pos hR htau),
    ← normalizedShrinkerMass_backward_slice_eq_intrinsicReducedVolume S T p htau]
  have htime : parabolicTime t0 R (parabolicBackward t0 R T - R * tau) = T - tau := by
    unfold parabolicTime parabolicBackward
    field_simp [hR.ne']
    ring
  have hmetric : scaleMetric (R * tau)⁻¹ (inv_pos.mpr (mul_pos hR htau))
      ((parabolicSolution S t0 R hR).metric
        (parabolicBackward t0 R T - R * tau)) =
      scaleMetric tau⁻¹ (inv_pos.mpr htau) (S.metric (T - tau)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    change (scaleMetric (R * tau)⁻¹ _
      (scaleMetric R hR (S.metric
        (parabolicTime t0 R (parabolicBackward t0 R T - R * tau))))).inner x v w = _
    rw [htime]
    simp only [scaleMetric_inner]
    field_simp
  rw [hmetric]
  congr 1
  funext x
  exact redLength_parabolic S t0 R T tau hR htau.le p x

omit [T2Space M] [SigmaCompactSpace M] in
theorem redLength_curvatureNormalizedSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau theta : ℝ) (htau : 0 < tau)
    (htheta : 0 ≤ theta) (p x : M) :
    redLength (curvatureNormalizedSolution S 0 tau⁻¹ (inv_pos.mpr htau))
        0 p x theta = redLength S 0 p x (tau * theta) := by
  change redLength (parabolicSolution S 0 tau⁻¹ (inv_pos.mpr htau))
    0 p x theta = redLength S 0 p x (tau * theta)
  have h := redLength_parabolic S 0 tau⁻¹ 0 (tau * theta)
    (inv_pos.mpr htau) (mul_nonneg htau.le htheta) p x
  simpa only [parabolicBackward, sub_self, mul_zero, inv_mul_cancel_left₀ htau.ne'] using h

theorem intrinsicReducedVolume_curvatureNormalizedSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (tau theta : ℝ) (htau : 0 < tau)
    (htheta : 0 < theta) (p : M) :
    intrinsicReducedVolume
        (curvatureNormalizedSolution S 0 tau⁻¹ (inv_pos.mpr htau))
        0 p theta = intrinsicReducedVolume S 0 p (tau * theta) := by
  change intrinsicReducedVolume (parabolicSolution S 0 tau⁻¹ (inv_pos.mpr htau))
    0 p theta = intrinsicReducedVolume S 0 p (tau * theta)
  have h := intrinsicReducedVolume_parabolic S 0 tau⁻¹ 0 (tau * theta)
    (inv_pos.mpr htau) (mul_pos htau htheta) p
  simpa only [parabolicBackward, sub_self, mul_zero, inv_mul_cancel_left₀ htau.ne'] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end ReducedVolumeScaling

section PoleEndpointAsymptoticMass

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance PoleEndpointAsymptoticMass.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointAsymptoticMass : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointAsymptoticMass : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointAsymptoticMass.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointAsymptoticMass.instT2SpaceM : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem poleRescaledFlowSeq_redVolume
    (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (i : ℕ) (p : F.M)
    {theta : ℝ} (htheta : 0 < theta) :
    redVolume ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S
      0 p theta = intrinsicReducedVolume F.S b p ((tau i + b) * theta) := by
  change intrinsicReducedVolume
      (parabolicSolution F.S b (tau i + b)⁻¹ (inv_pos.mpr (hsigma i)))
      0 p theta = intrinsicReducedVolume F.S b p ((tau i + b) * theta)
  have h := intrinsicReducedVolume_parabolic F.S b (tau i + b)⁻¹ b
    ((tau i + b) * theta) (inv_pos.mpr (hsigma i))
    (mul_pos (hsigma i) htheta) p
  simpa only [parabolicBackward, sub_self, mul_zero,
    inv_mul_cancel_left₀ (hsigma i).ne'] using h

theorem tendsto_poleRescaledFlowSeq_redVolume
    (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) (p : F.M)
    (hmono : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0))
    (eta : ℕ → ℕ)
    (hescape : Tendsto (fun k => tau (eta k) + b) atTop atTop)
    {theta : ℝ} (htheta : 0 < theta) :
    Tendsto (fun k => redVolume
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term (eta k)).S
        0 p theta) atTop (𝓝 (asymptoticReducedVolume F.S b p)) := by
  have h : Tendsto
      (fun k => intrinsicReducedVolume F.S b p ((tau (eta k) + b) * theta))
      atTop (𝓝 (asymptoticReducedVolume F.S b p)) :=
    intrinsicReducedVolume_tendsto_mul_atTop_of_antitone F.S b p hmono
      (fun k => hsigma (eta k)) hescape htheta
  have hseq :
      (fun k => redVolume
        ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term (eta k)).S
          0 p theta) =
      (fun k => intrinsicReducedVolume F.S b p ((tau (eta k) + b) * theta)) :=
    funext (fun k =>
      poleRescaledFlowSeq_redVolume F hcar hreg b hbmem tau q hsigma
        (eta k) p htheta)
  exact hseq.symm ▸ h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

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

local instance PoleEndpointAsymptoticMass.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointAsymptoticMass2 : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointAsymptoticMass2 : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointAsymptoticMass.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointAsymptoticMass.instT2SpaceM_2 : T2Space F.M := F.t2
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

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.lintegral_poleEndpoint_redDensity_limit_eq_asymptoticReducedVolume_of_tendsto
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi}
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (hmono : AntitoneOn (intrinsicReducedVolume F.S b p) (Ioi 0))
    (psi : ℕ → ℕ) (hpsi : StrictMono psi)
    (hescape : Tendsto (fun k => tau (phi (co.φ (psi k))) + b) atTop atTop)
    (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
    (∫⁻ y, ENNReal.ofReal (Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) =
        asymptoticReducedVolume F.S b p := by
  have hmass := Compactness.Fields.Open.HalfLineMetricConvergenceData.tendsto_poleEndpoint_redVolume_of_redLength
    F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase
    psi hpsi ell hconv ht hcomplete
  have hasymptotic := tendsto_poleRescaledFlowSeq_redVolume
    F hcar hreg b hbmem tau q hsigma p hmono
    (fun k => phi (co.φ (psi k))) hescape (show 0 < 1 - t by linarith)
  exact tendsto_nhds_unique hmass.2 hasymptotic

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.lintegral_poleEndpoint_redDensity_limit_eq_asymptoticReducedVolume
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
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I)
      ({ P with metric := co.gInf t } : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I))) :
    let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
    (∫⁻ y, ENNReal.ofReal (Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) =
        asymptoticReducedVolume F.S b p := by
  have hindex : Tendsto (fun k => phi (co.φ (psi k))) atTop atTop :=
    hphi.tendsto_atTop.comp (co.strictMono.tendsto_atTop.comp hpsi.tendsto_atTop)
  have htau := hescape.comp hindex
  have hselected : Tendsto (fun k => tau (phi (co.φ (psi k))) + b) atTop atTop := by
    apply tendsto_atTop.mpr
    intro C
    filter_upwards [htau.eventually_ge_atTop (C - b)] with k hk
    exact sub_le_iff_le_add.mp hk
  exact Compactness.Fields.Open.HalfLineMetricConvergenceData.lintegral_poleEndpoint_redDensity_limit_eq_asymptoticReducedVolume_of_tendsto
    F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase hmono
    psi hpsi hselected ell hconv ht hcomplete

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointAsymptoticMass
