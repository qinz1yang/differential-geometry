module

public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators

universe u uE uH


section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedNoncollapseLimitTopology : TopologicalSpace L.M := L.topology
local instance pointedNoncollapseLimitCharted : ChartedSpace H L.M := L.charted
local instance pointedNoncollapseLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedNoncollapseLimitC1 : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
local instance pointedNoncollapseLimitT2 : T2Space L.M := L.t2
local instance pointedNoncollapseLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedNoncollapseSequenceTermTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedNoncollapseSequenceTermCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedNoncollapseSequenceTermSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance pointedNoncollapseSequenceTermC1 (k : ℕ) :
    IsManifold I 1 (X.obj k).M :=
  IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
local instance pointedNoncollapseSequenceTermT2 (k : ℕ) :
    T2Space (X.obj k).M := (X.obj k).t2
local instance pointedNoncollapseSequenceTermSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance pointedNoncollapseSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Φ k) := metricSourceDomainTopology Φ k
local instance pointedNoncollapseSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Φ k) := metricSourceDomainChartedSpace Φ k
local instance pointedNoncollapseSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := metric_source_domain_smooth Φ k
local instance pointedNoncollapseSourceC1 (k : ℕ) :
    IsManifold I 1 (MetricSourceDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricSourceDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedNoncollapseSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Φ k) := metric_source_domain_t2 Φ k
local instance pointedNoncollapseSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
  metric_source_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Φ k)

local instance pointedNoncollapseTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Φ k) := metricTargetDomainTopology Φ k
local instance pointedNoncollapseTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Φ k) := metricTargetDomainChartedSpace Φ k
local instance pointedNoncollapseTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) := metric_target_domain_smooth Φ k
local instance pointedNoncollapseTargetC1 (k : ℕ) :
    IsManifold I 1 (MetricTargetDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricTargetDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedNoncollapseTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Φ k) := metric_target_domain_t2 Φ k
local instance pointedNoncollapseTargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
  metric_target_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Φ k)

variable {Φ}

private local instance pointedNCLimitTangentT2 : T2Space (TangentBundle I L.M) :=
  L.t2TangentBundle
private local instance pointedNCLimitMeasurable : MeasurableSpace L.M := borel L.M
private local instance pointedNCLimitBorel : BorelSpace L.M := ⟨rfl⟩
private local instance pointedNCApproxMeasurable (k : ℕ) : MeasurableSpace (X.obj k).M :=
  borel (X.obj k).M
private local instance pointedNCApproxBorel (k : ℕ) : BorelSpace (X.obj k).M := ⟨rfl⟩

theorem tensor_noncollapsed_below_scale_of_pointed_canonical_convergence_at_mapped_centers
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa R : ℝ)
    (hsource : ∀ (z : L.M) (r : ℝ), 0 < r → r ≤ R → ∀ᶠ i in atTop,
      (∀ y ∈ riemannianBallOf (X.obj (subseq i)).metric (Φ.map i z) r,
        r ^ 4 * normSq0S (X.obj (subseq i)).metric y 4
          (metricRm04At (X.obj (subseq i)).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (subseq i)).M) (X.obj (subseq i)).metric
          (riemannianBallOf (X.obj (subseq i)).metric (Φ.map i z) r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r → r ≤ R →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  intro z r hr hrR hcurvature
  have hreference (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [hcanonical k]
    rfl
  let n := Module.finrank ℝ E
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let s : ℕ → ℝ := fun j => r / (1 + epsilon j) ^ 2
  have hepsilon : Tendsto epsilon atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hone : Tendsto (fun j => 1 + epsilon j) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add hepsilon
  have hs : Tendsto s atTop (𝓝 r) := by
    simpa only [s, Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r)).div
        (hone.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hreal : Tendsto (fun j => ENNReal.ofReal (s j)) atTop (𝓝 (ENNReal.ofReal r)) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
  have hleft := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal kappa)
    (ENNReal.Tendsto.pow (n := n) hreal)
    (Or.inr ENNReal.ofReal_ne_top)
  have hsqrt : Tendsto (fun j => Real.sqrt ((1 + epsilon j) ^ n)) atTop
      (𝓝 (1 : ℝ)) := by
    simpa only [one_pow, Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (hone.pow n)
  have hcoef : Tendsto (fun j => ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)))
      atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [_root_.ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  have hright : Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ n)) *
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r))
      atTop (𝓝 (riemannianVolumeMeasure (I := I) (M := L.M) L.metric
        (riemannianBallOf L.metric z r))) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hcoef (Or.inl one_ne_zero)
  apply le_of_tendsto_of_tendsto' hleft hright
  intro j
  have he : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have h1 : 0 < 1 + epsilon j := by linarith
  have hsj : 0 < s j := div_pos hr (sq_pos_of_pos h1)
  have hbuffer : (1 + epsilon j) * s j < r := by
    calc
      (1 + epsilon j) * s j = r / (1 + epsilon j) := by
        dsimp only [s]
        field_simp [ne_of_gt h1]
      _ < r := (div_lt_self hr (by linarith))
  obtain ⟨kv, hkv⟩ := exists_pointed_buffered_ball_volume_le_at
    C hreference hcomplete z hsj he hbuffer he
  obtain ⟨kc, hkc⟩ := exists_pointed_ball_curvature_control
    C hcanonical hcomplete z hsj he hbuffer hcurvature
  have hsjR : s j ≤ R := by
    have hsr : s j ≤ r := div_le_self hr.le (one_le_pow₀ (by linarith))
    linarith
  obtain ⟨kn, hkn⟩ := eventually_atTop.1 (hsource z (s j) hsj hsjR)
  let k := max kv (max kc kn)
  have hkvk : kv ≤ k := Nat.le_max_left _ _
  have hkck : kc ≤ k := (Nat.le_max_left kc kn).trans (Nat.le_max_right _ _)
  have hknk : kn ≤ k := (Nat.le_max_right kc kn).trans (Nat.le_max_right _ _)
  exact (hkn k hknk (hkc k hkck)).trans (hkv k hkvk)

theorem tensor_noncollapsed_of_eventually_pointed_canonical_convergence_at_mapped_centers
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa : ℝ)
    (hsource : ∀ (z : L.M) (r : ℝ), 0 < r → ∀ᶠ i in atTop,
      (∀ y ∈ riemannianBallOf (X.obj (subseq i)).metric (Φ.map i z) r,
        r ^ 4 * normSq0S (X.obj (subseq i)).metric y 4
          (metricRm04At (X.obj (subseq i)).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (subseq i)).M) (X.obj (subseq i)).metric
          (riemannianBallOf (X.obj (subseq i)).metric (Φ.map i z) r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  intro z r hr hcurvature
  exact tensor_noncollapsed_below_scale_of_pointed_canonical_convergence_at_mapped_centers
    C hcanonical hcomplete kappa r (fun z' r' hr' _ => hsource z' r' hr') z r hr le_rfl hcurvature

theorem tensor_noncollapsed_of_eventually_pointed_canonical_convergence
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa : ℝ)
    (hsource : ∀ (r : ℝ), 0 < r → ∀ᶠ i in atTop, ∀ (p : (X.obj (subseq i)).M),
      (∀ y ∈ riemannianBallOf (X.obj (subseq i)).metric p r,
        r ^ 4 * normSq0S (X.obj (subseq i)).metric y 4
          (metricRm04At (X.obj (subseq i)).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (subseq i)).M) (X.obj (subseq i)).metric
          (riemannianBallOf (X.obj (subseq i)).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  apply tensor_noncollapsed_of_eventually_pointed_canonical_convergence_at_mapped_centers
    C hcanonical hcomplete kappa
  intro z r hr
  filter_upwards [hsource r hr] with i hi
  exact hi (Φ.map i z)

theorem tensor_noncollapsed_below_scale_of_eventually_pointed_canonical_convergence
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa R : ℝ)
    (hsource : ∀ (r : ℝ), 0 < r → r ≤ R → ∀ᶠ i in atTop, ∀ (p : (X.obj (subseq i)).M),
      (∀ y ∈ riemannianBallOf (X.obj (subseq i)).metric p r,
        r ^ 4 * normSq0S (X.obj (subseq i)).metric y 4
          (metricRm04At (X.obj (subseq i)).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj (subseq i)).M) (X.obj (subseq i)).metric
          (riemannianBallOf (X.obj (subseq i)).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r → r ≤ R →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  apply tensor_noncollapsed_below_scale_of_pointed_canonical_convergence_at_mapped_centers
    C hcanonical hcomplete kappa R
  intro z r hr hrR
  filter_upwards [hsource r hr hrR] with i hi
  exact hi (Φ.map i z)

theorem tensor_noncollapsed_of_pointed_canonical_convergence
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa : ℝ)
    (hsource : ∀ (i : ℕ) (p : (X.obj i).M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p r,
        r ^ 4 * normSq0S (X.obj i).metric y 4 (metricRm04At (X.obj i).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  exact tensor_noncollapsed_of_eventually_pointed_canonical_convergence C hcanonical
    hcomplete kappa (fun r hr => Eventually.of_forall fun i p => hsource (subseq i) p r hr)

theorem tensor_noncollapsed_of_pointed_canonical_convergence_of_expanding_scales
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (kappa : ℝ)
    (rho : ℕ → ℝ) (hscale : Tendsto (fun i => rho (subseq i)) atTop atTop)
    (hsource : ∀ (i : ℕ) (p : (X.obj i).M) (r : ℝ), 0 < r → r < rho i →
      (∀ y ∈ riemannianBallOf (X.obj i).metric p r,
        r ^ 4 * normSq0S (X.obj i).metric y 4 (metricRm04At (X.obj i).metric y) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
          (riemannianBallOf (X.obj i).metric p r)) :
    ∀ (z : L.M) (r : ℝ), 0 < r →
      (∀ x ∈ riemannianBallOf L.metric z r,
        r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  apply tensor_noncollapsed_of_eventually_pointed_canonical_convergence C hcanonical
    hcomplete kappa
  intro r hr
  filter_upwards [hscale.eventually (eventually_gt_atTop r)] with i hi p
  exact hsource (subseq i) p r hr hi

end Pointed


end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
