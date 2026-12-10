module

public import DifferentialGeometry.Analysis.Integration.Integral.GradientCutoff
public import DifferentialGeometry.Analysis.Integration.Integral.CutoffProfile
public import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeTightness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowReducedLength
public import Mathlib.Analysis.Real.Pi.Bounds
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

@[expose] public section

noncomputable section

section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance instMeasurableSpaceBackwardFlowReducedVolume : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩
local instance instMeasurableSpaceBackwardFlowReducedVolume2 (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩

theorem lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {theta : ℝ} (htheta : 0 < theta)
    (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) {phi : ℕ → ℕ}
    (hescape : Tendsto (tau ∘ phi) atTop atTop)
    (Phi : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps
      ((backwardFlowSequence F tau htau q).atTime (1 - theta)) P phi)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete P) (ell : P.M → ℝ)
    (hlim : ∀ x, Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (phi i) * theta))
      atTop (𝓝 (ell x))) :
    (∫⁻ x, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) theta ell x)
      ∂riemannianVolumeMeasure (I := I) (M := P.M) P.metric) =
        asymptoticReducedVolume F.S 0 p := by
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : ConnectedSpace F.M := hF.connected
  let X := (backwardFlowSequence F tau htau q).atTime (1 - theta)
  let sigma : ℕ → ℝ := fun i => tau i * theta
  have hsigma (i : ℕ) : 0 < sigma i := mul_pos (htau i) htheta
  let gs := fun i => scaleMetric (sigma i)⁻¹ (inv_pos.mpr (hsigma i))
    (F.S.metric (-sigma i))
  have hmetric0 (i : ℕ) : (X.obj i).metric =
      scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i)) (F.S.metric (-sigma i)) := by
    change ((backwardFlowSequence F tau htau q).term i).S.metric (1 - theta) = _
    rw [backwardFlowSequence_metric]
    congr 2
    dsimp only [sigma]
    ring
  have hmetric (i : ℕ) : (X.obj i).metric = scaleMetric theta htheta (gs i) := by
    rw [hmetric0]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [gs, sigma, scaleMetric_inner]
    field_simp
  let fs : ∀ i, (X.obj i).M → ℝ≥0∞ := fun i x => ENNReal.ofReal
    (perelmanDensity (Module.finrank ℝ E) theta (fun y => redLength F.S 0 p y (sigma i)) x)
  let μ : ℕ → Measure F.M := fun i =>
    riemannianVolumeMeasure (I := I) (M := F.M) (X.obj i).metric
  have hnonneg (i : ℕ) (x : F.M) : 0 ≤ redLength F.S 0 p x (sigma i) := by
    obtain ⟨B, hB⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (hsigma i).le
    intro t ht y
    simpa only [zero_sub] using (hB (-t) (neg_nonpos.mpr ht.1) y).1
  have hmeas (i : ℕ) : Measurable (fs i) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_redLength_of_ancient F hF p (hsigma i)).neg)).measurable
  have hbound (i : ℕ) (x : F.M) : fs i x ≤
      ENNReal.ofReal (perelmanDensityPrefactor (Module.finrank ℝ E) theta) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnonneg i x))
  have htotal : Tendsto (fun i => ∫⁻ x, fs (phi i) x ∂μ (phi i)) atTop
      (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    have ht := ancient_reducedVolume_tendsto_rescaled F hF p hescape htheta
    apply ht.congr'
    apply Eventually.of_forall
    intro i
    dsimp only [Function.comp_apply]
    rw [LGeometry.ReducedVolume.intrinsicReducedVolume_eq_lintegral_perelmanDensity_scaled F.S 0 p (htau (phi i)) htheta]
    simp only [zero_sub]
    change _ = ∫⁻ x, fs (phi i) x ∂riemannianVolumeMeasure (I := I) (M := F.M) (X.obj (phi i)).metric
    rw [hmetric0]
  apply Phi.lintegral_eq_of_tendsto_of_tightness C hcanonical hcomplete fs hmeas
    (fun K _ => ⟨_, ENNReal.ofReal_ne_top,
      Eventually.of_forall (fun i x _ => hbound (phi i) (Phi.map i x))⟩)
    (fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (hlim x).neg))) htotal
  intro ε hε
  obtain ⟨N, hN⟩ := ancient_exp_neg_redLength_uniform_tightness F hF
    (ell P.basepoint + 1) hε
  refine ⟨Real.sqrt theta * N, ?_⟩
  have hbase : ∀ᶠ i in atTop,
      redLength F.S 0 p (q (phi i)) (sigma (phi i)) ≤ ell P.basepoint + 1 := by
    filter_upwards [(hlim P.basepoint).eventually
      (gt_mem_nhds (lt_add_one (ell P.basepoint)))] with i hi
    have hbp : Phi.map i P.basepoint = q (phi i) := Phi.basepoint_map i
    rw [hbp] at hi
    exact hi.le
  filter_upwards [hbase] with i hi
  let T := {x : F.M | (N : ℝ) ≤ (riemannianEDistOf (gs (phi i)) (q (phi i)) x).toReal}
  have hsubset : (riemannianBallOf (gs (phi i)) (q (phi i)) (N : ℝ))ᶜ ⊆ T := by
    intro x hx
    have hn : ENNReal.ofReal (N : ℝ) ≤
        riemannianEDistOf (gs (phi i)) (q (phi i)) x := le_of_not_gt hx
    have hd := ENNReal.toReal_mono
      (riemannianEDistOf_ne_top (gs (phi i)) (q (phi i)) x) hn
    change (N : ℝ) ≤ (riemannianEDistOf (gs (phi i)) (q (phi i)) x).toReal
    simpa only [ENNReal.toReal_ofReal (Nat.cast_nonneg N)] using hd
  have hpref : perelmanDensityPrefactor (Module.finrank ℝ E) 1 ≤ 1 := by
    change (4 * Real.pi * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ 1
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  change (∫⁻ x in (riemannianBallOf (I := I) (M := F.M) (X.obj (phi i)).metric (q (phi i))
      (Real.sqrt theta * N))ᶜ, fs (phi i) x ∂μ (phi i)) ≤ ε
  dsimp only [μ, fs]
  rw [hmetric, DifferentialGeometry.riemannianBallOf_scaleMetric]
  have hscale := setLIntegral_perelmanDensity_scaleMetric (gs (phi i)) htheta zero_lt_one
    (fun y => redLength F.S 0 p y (sigma (phi i)))
    (riemannianBallOf (gs (phi i)) (q (phi i)) (N : ℝ))ᶜ
  rw [mul_one] at hscale
  rw [hscale]
  calc
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) 1
        (fun y => redLength F.S 0 p y (sigma (phi i))) x)
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (gs (phi i)) := lintegral_mono_set hsubset
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (Real.exp (-redLength F.S 0 p x (sigma (phi i))))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (gs (phi i)) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (Real.exp_pos _).le hpref
    _ ≤ ε := hN p (q (phi i)) (sigma (phi i)) (hsigma (phi i)) hi

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open scoped _root_.Manifold ContDiff NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
variable (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

theorem exists_backward_flow_reducedLength_limit_with_mass
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A)
    {T : ℝ} (hT : 1 ≤ T) :
    let X := backwardFlowSequence F tau htau q
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧ ∃ Phi : PointedCGHMaps (I := I) X (L.atTime 0) phi,
        ConnectedSpace L.M ∧ (∀ t : ℝ, t ≤ 0 → DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (I := I) (X := X) (L := L) t),
          (∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData (I := I)
            (Phi.atTime (I := I) (X := X) (L := L) t) k) ∧
          (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)) ∧
        ∃ (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M),
          (∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
            ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
              ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
                (G i t).inner x v w = ((X.term (phi i)).S.metric t).inner
                  (Phi.map i x) (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) ∧
          (∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
            ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ i ≥ N,
              ∀ t ∈ Icc a b,
                DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K r (G i t) (L.S.metric t) R < epsilon) ∧
        ∃ ell : C(L.M × Icc (1 : ℝ) T, ℝ),
          (∀ z, 0 ≤ ell z) ∧ ell (L.basepoint, ⟨1, le_rfl, hT⟩) ≤ A ∧
          (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
            ∀ x ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint R,
            ∀ y ∈ riemannianClosedBallOf (L.S.metric 0) L.basepoint R,
            ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
              (K : ℝ) * ((riemannianEDistOf (L.S.metric 0) x y).toReal + |(s : ℝ) - t|)) ∧
          (∀ S : Set (L.M × Icc (1 : ℝ) T), IsCompact S → TendstoUniformlyOn
            (fun i z => redLength F.S 0 p (Phi.map i z.1) (tau (phi i) * z.2)) ell atTop S) ∧
          ∀ theta : Icc (1 : ℝ) T,
            (∫⁻ x, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) theta
              (fun y => ell (y, theta)) x)
              ∂riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric (1 - theta))) =
                asymptoticReducedVolume F.S 0 p := by
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  obtain ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconv,
      R, G, hG, hmetric, ell, hnonneg, hbaseLimit, hLip, hpotential⟩ :=
    exists_backward_flow_reducedLength_limit_with_uniform_metric_convergence F hF p tau htau q hbase hT
  refine ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconv,
    R, G, hG, hmetric, ell, hnonneg, hbaseLimit, hLip, hpotential, ?_⟩
  intro theta
  have htheta : 0 < (theta : ℝ) := zero_lt_one.trans_le theta.property.1
  have ht : 1 - (theta : ℝ) ≤ 0 := sub_nonpos.mpr theta.property.1
  obtain ⟨C, hcanonical, _⟩ := hconv (1 - theta) ht
  apply lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit F hF
    p tau htau q htheta (L.atTime (1 - theta)) (hescape.comp hphi.tendsto_atTop)
    (Phi.atTime (I := I) (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta))
    C hcanonical (hcomplete (1 - theta) ht) (fun y => ell (y, theta))
  intro x
  change Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (phi i) * (theta : ℝ)))
    atTop (𝓝 (ell (x, theta)))
  have hh := (hpotential {(x, theta)} isCompact_singleton).tendsto_at (mem_singleton (x, theta))
  exact hh

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
local instance instMeasurableBackwardFlowReducedVolumeLimit (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    MeasurableSpace L.M := borel L.M
private local instance (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    BorelSpace L.M := ⟨rfl⟩

theorem integrable_backward_flow_limit_perelmanDensity
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ}
    (hconv : ∀ theta : Icc (1 : ℝ) T,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)),
      ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)) i)
    (hcomplete : ∀ theta : Icc (1 : ℝ) T, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime (1 - theta)))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric I L.M) :
    Integrable (fun z : Icc (1 : ℝ) T × L.M =>
      Analysis.Integration.Measure.riemannianVolumeDensity R (L.S.metric (1 - z.1)) z.2 *
        perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) := by
  have hρ := Analysis.Integration.Measure.riemannianVolumeDensity_family_continuousOn R L.S.metric
    L.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier
  have hρc : Continuous (fun z : Icc (1 : ℝ) T × L.M =>
      Analysis.Integration.Measure.riemannianVolumeDensity R (L.S.metric (1 - z.1)) z.2) :=
    hρ.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨show 1 - (z.1 : ℝ) ≤ 0 from sub_nonpos.mpr z.1.property.1, mem_univ _⟩)
  have hu : Continuous (fun z : Icc (1 : ℝ) T × L.M =>
      perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2) := by
    unfold perelmanDensity perelmanDensityPrefactor
    apply Continuous.mul
    · apply Continuous.rpow_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (ne_of_gt (zero_lt_one.trans_le z.1.property.1)))
    · exact Real.continuous_exp.comp (ell.continuous.comp continuous_swap).neg
  have hw := (hρc.mul hu).aestronglyMeasurable
    (μ := μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R))
  apply Analysis.Integration.Measure.integrable_prod_volumeDensity_smul_of_lintegral_norm_le μ R
    (fun theta => L.S.metric (1 - theta))
    (fun z => perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2) hw
    (C := 1) ENNReal.one_ne_top
  filter_upwards [] with theta
  have htheta : 0 < (theta : ℝ) := zero_lt_one.trans_le theta.property.1
  have hnonneg (x : L.M) : 0 ≤ perelmanDensity (Module.finrank ℝ E) theta
      (fun y => ell (y, theta)) x := by
    exact (mul_pos (prefactor_pos _ htheta) (Real.exp_pos _)).le
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  obtain ⟨C, hcanonical⟩ := hconv theta
  have hmass := lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit F hF
    p tau htau q htheta (L.atTime (1 - theta)) hescape
    (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta))
    C hcanonical (hcomplete theta) (fun y => ell (y, theta)) (hlim theta)
  exact hmass.le.trans (ancient_asymptoticReducedVolume_le_one F hF p)
theorem tendsto_integral_backward_flow_limit_perelmanDensity_cutoff
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ}
    (hconv : ∀ theta : Icc (1 : ℝ) T,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)),
      ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)) i)
    (hcomplete : ∀ theta : Icc (1 : ℝ) T, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime (1 - theta)))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric I L.M)
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → NNReal) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ z : Icc (1 : ℝ) T × L.M,
      Analysis.Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.metric 0) L.basepoint z.2) *
      (ψ z.1 * (Analysis.Integration.Measure.riemannianVolumeDensity R (L.S.metric (1 - z.1)) z.2 *
        perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2))
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) l
      (𝓝 ((∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal)) := by
  let _ := riemannianVolumeMeasure_sigmaFinite R
  let g : Icc (1 : ℝ) T → SmoothRiemannianMetric I L.M := fun theta => L.S.metric (1 - theta)
  let ρ : Icc (1 : ℝ) T × L.M → ℝ := fun z => Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2
  let u : Icc (1 : ℝ) T → L.M → ℝ := fun theta =>
    perelmanDensity (Module.finrank ℝ E) theta (fun y => ell (y, theta))
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) :=
    integrable_backward_flow_limit_perelmanDensity F hF p tau htau q L hescape Phi
      hconv hcomplete ell hlim μ R
  have hw : Integrable (fun z => ψ z.1 * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => ψ.norm_coe_le_norm z.1)
  have hmass (theta : Icc (1 : ℝ) T) :
      (∫ x, ρ (theta, x) * u theta x
        ∂riemannianVolumeMeasure (I := I) (M := L.M) R) =
        (asymptoticReducedVolume F.S 0 p).toReal := by
    have he := Analysis.Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul R (g theta) (u theta)
    change (∫ x, u theta x ∂riemannianVolumeMeasure (I := I) (M := L.M) (g theta)) =
      (∫ x, ρ (theta, x) * u theta x ∂riemannianVolumeMeasure (I := I) (M := L.M) R) at he
    rw [← he]
    have hu : Continuous (u theta) := by
      unfold u perelmanDensity
      exact continuous_const.mul (Real.continuous_exp.comp
        (ell.continuous.comp (continuous_id.prodMk continuous_const)).neg)
    have hu0 (x : L.M) : 0 ≤ u theta x :=
      (mul_pos (prefactor_pos _ (zero_lt_one.trans_le theta.property.1)) (Real.exp_pos _)).le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hu.aestronglyMeasurable]
    obtain ⟨C, hC⟩ := hconv theta
    exact congrArg ENNReal.toReal
      (lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit F hF
        p tau htau q (zero_lt_one.trans_le theta.property.1) (L.atTime (1 - theta)) hescape
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta))
        C hC (hcomplete theta) (fun y => ell (y, theta)) (hlim theta))
  have htotal : (∫ z, ψ z.1 * (ρ z * u z.1 z.2)
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) =
      (∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal := by
    rw [integral_prod _ hw]
    simp_rw [integral_const_mul, hmass]
    exact integral_mul_const _ _
  have h := Analysis.Integration.Integral.tendsto_integral_evalue_smul
    ((DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (L.S.metric 0) L.basepoint).comp continuous_snd).aemeasurable
    (Eventually.of_forall fun z => riemannianEDistOf_ne_top (L.S.metric 0) L.basepoint z.2)
    hw a ha
  rw [htotal] at h
  exact h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end

section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory _root_.Bundle
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff ENNReal NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
local instance instMeasurableBackwardFlowDensityFlux
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    MeasurableSpace L.M := borel L.M
private local instance (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    BorelSpace L.M := ⟨rfl⟩

private theorem backward_flow_limit_cutoff_flux_integrable_and_tendsto
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ)) :
    let f : NNReal → Icc (1 : ℝ) T × L.M → ℝ := fun b z =>
      Analysis.Integration.Measure.riemannianVolumeDensity (L.S.metric 0) (L.S.metric (1 - z.1)) z.2 * ψ z.1 *
        (L.S.metric (1 - z.1)).inner z.2
          (gradFun (L.S.metric (1 - z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
          (gradFun (L.S.metric (1 - z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((b : ℝ≥0∞) * riemannianEDistOf (L.S.metric 0) L.basepoint y)) z.2);
    (∀ b, Integrable (f b)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0)))) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
        (a : ι → NNReal), Tendsto a l (𝓝 0) →
          Tendsto (fun i => ∫ z, |f (a i) z|
            ∂(μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0)))) l (𝓝 0) := by
  intro f
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology L.M := ChartedSpace.secondCountable_of_sigmaCompact H L.M
  let g := L.S.metric 0
  let h : Icc (1 : ℝ) T → SmoothRiemannianMetric I L.M := fun theta => L.S.metric (1 - theta)
  let ρ : Icc (1 : ℝ) T × L.M → ℝ := fun z => Analysis.Integration.Measure.riemannianVolumeDensity g (h z.1) z.2
  let u : Icc (1 : ℝ) T → L.M → ℝ := fun theta =>
    perelmanDensity (Module.finrank ℝ E) theta (fun y => ell (y, theta))
  have ht (theta : Icc (1 : ℝ) T) : 1 - (theta : ℝ) ∈ Icc (1 - T) (0 : ℝ) :=
    ⟨sub_le_sub_left theta.property.2 1, sub_nonpos.mpr theta.property.1⟩
  have hconv' (theta : Icc (1 : ℝ) T) := hconv (1 - theta) (ht theta)
  have href (t : ℝ) (ht : t ∈ Icc (1 - T) (0 : ℝ)) :
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
        ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    obtain ⟨C, hC⟩ := hconv t ht
    refine ⟨C, fun i => ?_⟩
    rw [hC i]
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.canonicalSourceData_referenceMetric_eq_limitMetric _ i
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) :=
    integrable_backward_flow_limit_perelmanDensity F hF p tau htau q L hescape Phi
      hconv' (fun theta => hcomplete (1 - theta) (ht theta)) ell hlim μ g
  have hw : Integrable (fun z => |ψ z.1| * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs, abs_abs] using ψ.norm_coe_le_norm z.1)
  have hu0 (theta : Icc (1 : ℝ) T) (x : L.M) : 0 ≤ u theta x :=
    (mul_pos (prefactor_pos _ (zero_lt_one.trans_le theta.property.1)) (Real.exp_pos _)).le
  have hρ0 (z : Icc (1 : ℝ) T × L.M) : 0 ≤ ρ z := (Analysis.Integration.Measure.riemannianVolumeDensity_pos _ _ _).le
  have hmc (t : ℝ) (ht : t ∈ Icc (1 - T) (0 : ℝ)) (x : L.M) (v : TangentSpace I x) :
      Tendsto (fun n => (((backwardFlowSequence F tau htau q).term (subseq n)).S.metric t).inner
        (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x v))
        atTop (𝓝 ((L.S.metric t).inner x v v)) := by
    obtain ⟨C, hC⟩ := href t ht
    exact C.tendsto_pullback_inner hC x v v
  have hgh (theta : Icc (1 : ℝ) T) (x : L.M) (v : TangentSpace I x) :
      g.inner x v v ≤ (h theta).inner x v v :=
    backward_flow_limit_metric_inner_antitoneOn F hF tau htau q L Phi
      (J := Icc (1 - T) (0 : ℝ))
      (fun _ ht => ht.2) hmc x v (ht theta) ⟨sub_nonpos.mpr hT, le_rfl⟩ (ht theta).2
  obtain ⟨C, hC⟩ := exists_backward_flow_limit_perelmanDensity_gradient_le_linear_distance
    F hF p tau htau q L Phi hT href
      hcomplete ell (fun w => hlim w.2 w.1)
  have hρc : Continuous ρ :=
    (Analysis.Integration.Measure.riemannianVolumeDensity_family_continuousOn g L.S.metric
      L.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier).comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨show 1 - (z.1 : ℝ) ≤ 0 from sub_nonpos.mpr z.1.property.1, mem_univ _⟩)
  have huc : Continuous u.uncurry := by
    unfold u perelmanDensity perelmanDensityPrefactor Function.uncurry
    apply Continuous.mul
    · apply Continuous.rpow_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (ne_of_gt (zero_lt_one.trans_le z.1.property.1)))
    · exact Real.continuous_exp.comp (ell.continuous.comp continuous_swap).neg
  have hhc : Continuous (fun z : Icc (1 : ℝ) T × L.M => (⟨z.2, (h z.1).inner z.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    L.isSolution.smoothMetric.metricCLMSection_continuousOn_carrier.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨show 1 - (z.1 : ℝ) ≤ 0 from sub_nonpos.mpr z.1.property.1, mem_univ _⟩)
  have hw' : Integrable (fun z => |ρ z * ψ z.1| * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) := by
    apply hw.congr
    filter_upwards [] with z
    rw [abs_mul, abs_of_nonneg (hρ0 z)]
    ring
  have hv := (hρc.mul (ψ.continuous.comp continuous_fst)).measurable
  constructor
  · intro b
    exact Analysis.integrable_mul_inner_grad_distance_cutoff
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) b g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall fun z => hu0 z.1 z.2)
      hv hw' L.basepoint C (Eventually.of_forall fun z => hC z.1 z.2)
  · intro ι l _ a ha
    exact Analysis.tendsto_integral_abs_mul_inner_grad_distance_cutoff
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) a ha g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall fun z => hu0 z.1 z.2)
      hv hw' L.basepoint C (Eventually.of_forall fun z => hC z.1 z.2)

theorem integrable_backward_flow_limit_perelmanDensity_cutoff_flux
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    (b : NNReal) :
    Integrable (fun z : Icc (1 : ℝ) T × L.M =>
      Analysis.Integration.Measure.riemannianVolumeDensity (L.S.metric 0) (L.S.metric (1 - z.1)) z.2 * ψ z.1 *
        (L.S.metric (1 - z.1)).inner z.2
          (gradFun (L.S.metric (1 - z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
          (gradFun (L.S.metric (1 - z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((b : ℝ≥0∞) * riemannianEDistOf (L.S.metric 0) L.basepoint y)) z.2))
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0))) := by
  exact (backward_flow_limit_cutoff_flux_integrable_and_tendsto.{u, uE, uH, 0}
    F hF p tau htau q L hescape Phi hT hconv hcomplete ell hlim μ ψ).1 b

theorem tendsto_integral_abs_backward_flow_limit_perelmanDensity_cutoff_flux
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ z : Icc (1 : ℝ) T × L.M,
      |Analysis.Integration.Measure.riemannianVolumeDensity (L.S.metric 0) (L.S.metric (1 - z.1)) z.2 * ψ z.1 *
        (L.S.metric (1 - z.1)).inner z.2
          (gradFun (L.S.metric (1 - z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
          (gradFun (L.S.metric (1 - z.1)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
            ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.metric 0) L.basepoint y)) z.2)|
      ∂(μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0)))) l (𝓝 0) := by
  exact (backward_flow_limit_cutoff_flux_integrable_and_tendsto
    F hF p tau htau q L hescape Phi hT hconv hcomplete ell hlim μ ψ).2 a ha

theorem tendsto_integral_backward_flow_limit_perelmanDensity_cutoff_flux
    (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ theta : Icc (1 : ℝ) T, ψ theta *
      ∫ x : L.M, (L.S.metric (1 - theta)).inner x
        (gradFun (L.S.metric (1 - theta))
          (perelmanDensity (Module.finrank ℝ E) theta (fun y => ell (y, theta))) x)
        (gradFun (L.S.metric (1 - theta)) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
          ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.metric 0) L.basepoint y)) x)
        ∂riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric (1 - theta)) ∂μ)
      l (𝓝 0) := by
  let g : Icc (1 : ℝ) T → SmoothRiemannianMetric I L.M := fun theta => L.S.metric (1 - theta)
  let V : ι → Icc (1 : ℝ) T × L.M → ℝ := fun i z =>
    (g z.1).inner z.2
      (gradFun (g z.1) (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
      (gradFun (g z.1) (fun y => Analysis.Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.metric 0) L.basepoint y)) z.2)
  let w : ι → Icc (1 : ℝ) T × L.M → ℝ := fun i z =>
    Analysis.Integration.Measure.riemannianVolumeDensity (L.S.metric 0) (g z.1) z.2 * ψ z.1 * V i z
  have hi (i : ι) : Integrable (w i)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0))) :=
    integrable_backward_flow_limit_perelmanDensity_cutoff_flux F hF p tau htau q L hescape
      Phi hT hconv hcomplete ell hlim μ ψ (a i)
  have habs : Tendsto (fun i => ∫ z, |w i z|
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0))) l (𝓝 0) :=
    tendsto_integral_abs_backward_flow_limit_perelmanDensity_cutoff_flux F hF p tau htau q L hescape
      Phi hT hconv hcomplete ell hlim μ ψ a ha
  have hlimw : Tendsto (fun i => ∫ z, w i z
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0))) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) habs
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (w i)
  have heq (i : ι) : (∫ z, w i z
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0))) =
      ∫ theta, ψ theta * ∫ x, V i (theta, x)
        ∂riemannianVolumeMeasure (I := I) (M := L.M) (g theta) ∂μ := by
    have hf : Integrable (fun z : Icc (1 : ℝ) T × L.M =>
        Analysis.Integration.Measure.riemannianVolumeDensity (L.S.metric 0) (g z.1) z.2 • (ψ z.1 * V i z))
        (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0))) := by
      convert hi i using 1
      funext z
      simp only [w, smul_eq_mul, mul_assoc]
    calc
      _ = ∫ z, Analysis.Integration.Measure.riemannianVolumeDensity (L.S.metric 0) (g z.1) z.2 • (ψ z.1 * V i z)
          ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.metric 0)) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [w, smul_eq_mul, mul_assoc]
      _ = ∫ theta, ∫ x, ψ theta * V i (theta, x)
          ∂riemannianVolumeMeasure (I := I) (M := L.M) (g theta) ∂μ :=
        Analysis.Integration.Measure.integral_prod_volumeDensity_smul μ (L.S.metric 0) g (fun z => ψ z.1 * V i z) hf
      _ = _ := by simp only [integral_const_mul]
  simp_rw [heq] at hlimw
  exact hlimw

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
end
