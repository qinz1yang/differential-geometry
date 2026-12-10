module

public import DifferentialGeometry.Geometry.Comparison.Volume.PointedLimitAVR
public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
public import DifferentialGeometry.Geometry.Comparison.Volume.PointedConvergence
public import DifferentialGeometry.Geometry.Curvature.RicciNonnegativeConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph

@[expose] public section

section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Geometry.Curvature

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section NestedSource

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

def nestedSourceOpen (k₀ k : ℕ) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainTopology (I := I) Phi k
    TopologicalSpace.Opens (MetricSourceDomain (I := I) Phi k) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  exact ⟨Subtype.val ⁻¹' Phi.source k₀,
    (Phi.source_open k₀).preimage continuous_subtype_val⟩

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
noncomputable def nestedSourceDiffeomorph (k₀ k : ℕ) (hkk : k₀ ≤ k) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainTopology (I := I) Phi k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainChartedSpace (I := I) Phi k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
      metric_source_domain_smooth (I := I) Phi k
    Diffeomorph I I (metricSourceOpenSubset (I := I) Phi k₀)
      (nestedSourceOpen (I := I) Phi k₀ k) ∞ := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : IsManifold I ∞ L.M := L.smooth
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  have hmono : (metricSourceOpenSubset (I := I) Phi k₀ : Set L.M) ⊆
      (metricSourceOpenSubset (I := I) Phi k : Set L.M) :=
    Phi.source_exhausts.monotone hkk
  refine
    { toFun := fun x =>
        (⟨⟨x.1, hmono x.2⟩, x.2⟩ : nestedSourceOpen (I := I) Phi k₀ k)
      invFun := fun y => (⟨y.1.1, y.2⟩ : metricSourceOpenSubset (I := I) Phi k₀)
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro x
    exact Subtype.ext rfl
  · intro y
    exact Subtype.ext rfl
  · intro x
    refine DifferentialGeometry.codRestr_contMDiffAt
      (V := nestedSourceOpen (I := I) Phi k₀ k)
      (f := fun x : metricSourceOpenSubset (I := I) Phi k₀ =>
        (⟨x.1, hmono x.2⟩ : metricSourceOpenSubset (I := I) Phi k))
      (fun x => x.2) ?_
    refine DifferentialGeometry.codRestr_contMDiffAt
      (V := metricSourceOpenSubset (I := I) Phi k)
      (f := fun x : metricSourceOpenSubset (I := I) Phi k₀ => (x.1 : L.M))
      (fun x => hmono x.2) ?_
    exact (contMDiff_subtype_val (I := I) (M := L.M)
      (U := metricSourceOpenSubset (I := I) Phi k₀)).contMDiffAt
  · intro y
    refine DifferentialGeometry.codRestr_contMDiffAt
      (V := metricSourceOpenSubset (I := I) Phi k₀)
      (f := fun y : nestedSourceOpen (I := I) Phi k₀ k => (y.1.1 : L.M))
      (fun y => y.2) ?_
    exact ((contMDiff_subtype_val (I := I) (M := L.M)
        (U := metricSourceOpenSubset (I := I) Phi k)).comp
      (contMDiff_subtype_val (I := I) (M := MetricSourceDomain (I := I) Phi k)
        (U := nestedSourceOpen (I := I) Phi k₀ k))).contMDiffAt

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
    [I.Boundaryless] in
theorem nestedSourceDiffeomorph_mfderiv (k₀ k : ℕ) (hkk : k₀ ≤ k)
    :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainTopology (I := I) Phi k
    letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
      metricSourceDomainChartedSpace (I := I) Phi k
    letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
      metric_source_domain_smooth (I := I) Phi k
    ∀ (x : metricSourceOpenSubset (I := I) Phi k₀) (v : TangentSpace I x),
      mfderiv I I (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) x v = v := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  let : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  let : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  have hmono : (metricSourceOpenSubset (I := I) Phi k₀ : Set L.M) ⊆
      (metricSourceOpenSubset (I := I) Phi k : Set L.M) :=
    Phi.source_exhausts.monotone hkk
  intro x v
  have hcomp₁ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := I)
    (M := metricSourceOpenSubset (I := I) Phi k₀)
    (N := MetricSourceDomain (I := I) Phi k)
    (U := nestedSourceOpen (I := I) Phi k₀ k)
    (f := nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) x
  have hcomp₂ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := I)
    (M := metricSourceOpenSubset (I := I) Phi k₀)
    (N := L.M)
    (U := metricSourceOpenSubset (I := I) Phi k)
    (f := fun y : metricSourceOpenSubset (I := I) Phi k₀ =>
      (⟨y.1, hmono y.2⟩ : metricSourceOpenSubset (I := I) Phi k)) x
  have hid := DifferentialGeometry.mfderiv_subtype_val (I := I)
    (U := metricSourceOpenSubset (I := I) Phi k₀) x
  have hfun : (fun y : metricSourceOpenSubset (I := I) Phi k₀ =>
        ((nestedSourceDiffeomorph (I := I) Phi k₀ k hkk y :
          nestedSourceOpen (I := I) Phi k₀ k) : MetricSourceDomain (I := I) Phi k)) =
      (fun y : metricSourceOpenSubset (I := I) Phi k₀ =>
        (⟨y.1, hmono y.2⟩ : MetricSourceDomain (I := I) Phi k)) :=
    funext fun y => rfl
  have hmove : mfderiv I I (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) x =
      ContinuousLinearMap.id ℝ E := by
    rw [← hcomp₁, hfun, ← hcomp₂]
    exact hid
  rw [hmove]
  rfl

end NestedSource

section TransportedMetrics

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

noncomputable def fixedSourceLimitMetric (k₀ : ℕ) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    SmoothRiemannianMetric I (metricSourceOpenSubset (I := I) Phi k₀) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : T2Space (MetricSourceDomain (I := I) Phi k₀) :=
    metric_source_domain_t2 (I := I) Phi k₀
  exact L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k₀)

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
theorem fixedSourceLimitMetric_eq_restrictOpen (k₀ : ℕ) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : T2Space L.M := L.t2
    fixedSourceLimitMetric (I := I) Phi k₀ =
      L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k₀) := by
  rfl

noncomputable def transportedSourceMetric (k₀ k : ℕ) (hkk : k₀ ≤ k) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    SmoothRiemannianMetric I (metricSourceOpenSubset (I := I) Phi k₀) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  letI : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  letI : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
  letI : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  letI : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  letI : TopologicalSpace (MetricTargetDomain (I := I) Phi k) :=
    metricTargetDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricTargetDomain (I := I) Phi k) :=
    metricTargetDomainChartedSpace (I := I) Phi k
  letI : T2Space (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_smooth (I := I) Phi k
  let targetMetric := (X.obj (subseq k)).metric.restrictOpen
    (I := I) (metricTargetOpenSubset (I := I) Phi k)
  let sourceMetric := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetMetric
    (metricSourceTargetDiffeomorph (I := I) Phi k)
  let F := nestedSourceDiffeomorph (I := I) Phi k₀ k hkk
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
    (sourceMetric.restrictOpen (I := I) (nestedSourceOpen (I := I) Phi k₀ k)) F

noncomputable def transportedLimitMetric (k₀ k : ℕ) (hkk : k₀ ≤ k) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    SmoothRiemannianMetric I (metricSourceOpenSubset (I := I) Phi k₀) := by
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  letI : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  letI : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  letI : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  let sourceLimit := L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)
  let F := nestedSourceDiffeomorph (I := I) Phi k₀ k hkk
  exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
    (sourceLimit.restrictOpen (I := I) (nestedSourceOpen (I := I) Phi k₀ k)) F

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [I.Boundaryless] in
theorem transportedLimitMetric_eq (k₀ k : ℕ) (hkk : k₀ ≤ k) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    transportedLimitMetric (I := I) Phi k₀ k hkk =
      fixedSourceLimitMetric (I := I) Phi k₀ := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  let : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  let : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  let : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  have metric_ext : ∀ g₁ g₂ : SmoothRiemannianMetric I
      (metricSourceOpenSubset (I := I) Phi k₀),
      (∀ (x : metricSourceOpenSubset (I := I) Phi k₀) (v w : TangentSpace I x),
        g₁.inner x v w = g₂.inner x v w) → g₁ = g₂ := by
    intro g₁ g₂ h
    obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g₁
    obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g₂
    have hi : i₁ = i₂ :=
      funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
        h x v w
    subst hi
    rfl
  have hpull : transportedLimitMetric (I := I) Phi k₀ k hkk =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
        ((L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)).restrictOpen
          (I := I) (nestedSourceOpen (I := I) Phi k₀ k))
        (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) := rfl
  rw [hpull]
  apply metric_ext
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  rw [nestedSourceDiffeomorph_mfderiv (I := I) Phi k₀ k hkk x v,
    nestedSourceDiffeomorph_mfderiv (I := I) Phi k₀ k hkk x w]
  have h₁ : (((L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)).restrictOpen
        (I := I) (nestedSourceOpen (I := I) Phi k₀ k)).inner
        (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x)) v w =
      ((L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)).inner
        ((nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x :
          nestedSourceOpen (I := I) Phi k₀ k) : MetricSourceDomain (I := I) Phi k)) v w :=
    SmoothRiemannianMetric.restrictOpen_inner (I := I)
      (M := MetricSourceDomain (I := I) Phi k)
      (L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k))
      (nestedSourceOpen (I := I) Phi k₀ k)
      (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x) v w
  rw [h₁]
  have h₂ : ((L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)).inner
        ((nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x :
          nestedSourceOpen (I := I) Phi k₀ k) : MetricSourceDomain (I := I) Phi k)) v w =
      L.metric.inner (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x : L.M) v w :=
    SmoothRiemannianMetric.restrictOpen_inner (I := I) (M := L.M) L.metric
      (metricSourceOpenSubset (I := I) Phi k)
      ((nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x :
        nestedSourceOpen (I := I) Phi k₀ k) : MetricSourceDomain (I := I) Phi k) v w
  rw [h₂]
  have h₃ : (fixedSourceLimitMetric (I := I) Phi k₀).inner x v w =
      (L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k₀)).inner x v w :=
    rfl
  rw [h₃]
  rw [SmoothRiemannianMetric.restrictOpen_inner (I := I) (M := L.M) L.metric
    (metricSourceOpenSubset (I := I) Phi k₀) x v w]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem transportedSourceMetric_derivNorm_le
    (k₀ k p a : ℕ) (hkk : k₀ ≤ k) (ha : a ≤ p) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : T2Space L.M := L.t2
    letI : IsManifold I ∞ L.M := L.smooth
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    ∀ x : metricSourceOpenSubset (I := I) Phi k₀,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a
        (transportedSourceMetric (I := I) Phi k₀ k hkk)
        (fixedSourceLimitMetric (I := I) Phi k₀)
        (fixedSourceLimitMetric (I := I) Phi k₀) x ≤
          (canonicalMetricSourceData (I := I) Phi k).derivNormSupOn
            (I := I) ({(x : L.M)} : Set L.M) p := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  let : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  let : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  let : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  let : SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_sigma_compact (I := I) Phi k
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.source_open k))
  let : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  let : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  let : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
  let : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
  let : TopologicalSpace (MetricTargetDomain (I := I) Phi k) :=
    metricTargetDomainTopology (I := I) Phi k
  let : ChartedSpace H (MetricTargetDomain (I := I) Phi k) :=
    metricTargetDomainChartedSpace (I := I) Phi k
  let : T2Space (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_t2 (I := I) Phi k
  let : IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_smooth (I := I) Phi k
  have hlim : transportedLimitMetric (I := I) Phi k₀ k hkk =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
        ((L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)).restrictOpen
          (I := I) (nestedSourceOpen (I := I) Phi k₀ k))
        (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) := rfl
  have hsrc : transportedSourceMetric (I := I) Phi k₀ k hkk =
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
        ((DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
            ((X.obj (subseq k)).metric.restrictOpen (I := I)
              (metricTargetOpenSubset (I := I) Phi k))
            (metricSourceTargetDiffeomorph (I := I) Phi k)).restrictOpen
          (I := I) (nestedSourceOpen (I := I) Phi k₀ k))
        (nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) := rfl
  intro x
  rw [hsrc, ← transportedLimitMetric_eq (I := I) Phi k₀ k hkk, hlim]
  have hsig : SigmaCompactSpace (nestedSourceOpen (I := I) Phi k₀ k) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
        (nestedSourceOpen (I := I) Phi k₀ k).isOpen)
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_pullback (I := I)
    (Phi := nestedSourceDiffeomorph (I := I) Phi k₀ k hkk) (a := a) (x := x)]
  rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) (M := MetricSourceDomain (I := I) Phi k)
    (U := nestedSourceOpen (I := I) Phi k₀ k) (a := a)
    (x := nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x)]
  have hK : IsCompact (metricSourceCompactSet (I := I) Phi k ({(x : L.M)} : Set L.M)) :=
    metric_source_compact_set_is_compact (I := I) Phi k isCompact_singleton (by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact Phi.source_exhausts.monotone hkk x.2)
  have hx' : ((nestedSourceDiffeomorph (I := I) Phi k₀ k hkk x :
        nestedSourceOpen (I := I) Phi k₀ k) : MetricSourceDomain (I := I) Phi k) ∈
      metricSourceCompactSet (I := I) Phi k ({(x : L.M)} : Set L.M) := by
    change (x : L.M) ∈ ({(x : L.M)} : Set L.M)
    exact Set.mem_singleton _
  have hsup := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hK (a := a) (p := p) ha
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
      ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset (I := I) Phi k))
      (metricSourceTargetDiffeomorph (I := I) Phi k))
    (L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k))
    (L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)) hx'
  have hDsup : (canonicalMetricSourceData (I := I) Phi k).derivNormSupOn
      (I := I) ({(x : L.M)} : Set L.M) p =
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I)
        (metricSourceCompactSet (I := I) Phi k ({(x : L.M)} : Set L.M)) p
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
          ((X.obj (subseq k)).metric.restrictOpen (I := I)
            (metricTargetOpenSubset (I := I) Phi k))
          (metricSourceTargetDiffeomorph (I := I) Phi k))
        (L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k))
        (L.metric.restrictOpen (I := I) (metricSourceOpenSubset (I := I) Phi k)) := rfl
  rw [hDsup]
  exact hsup

omit [NeZero (Module.finrank ℝ E)] in
theorem transportedSourceMetric_ricci_nonneg
    (hRic : ∀ i : ℕ,
      let Y := X.obj i
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
        (I := I) Y.metric 0)
    (k₀ k : ℕ) (hkk : k₀ ≤ k) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : T2Space L.M := L.t2
    letI : IsManifold I ∞ L.M := L.smooth
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
      (I := I) (transportedSourceMetric (I := I) Phi k₀ k hkk) 0 := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : T2Space L.M := L.t2
  let : IsManifold I ∞ L.M := L.smooth
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  let : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  let : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
  let : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
  let : SigmaCompactSpace (X.obj (subseq k)).M := (X.obj (subseq k)).sigmaCompact
  have hsigS : IsSigmaCompact (Phi.source k) :=
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.source_open k)
  have hsigT : IsSigmaCompact (Phi.target k) :=
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Phi.target_open k)
  let : TopologicalSpace (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainTopology (I := I) Phi k
  let : ChartedSpace H (MetricSourceDomain (I := I) Phi k) :=
    metricSourceDomainChartedSpace (I := I) Phi k
  let : T2Space (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_t2 (I := I) Phi k
  let : IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_smooth (I := I) Phi k
  let : SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
    metric_source_domain_sigma_compact (I := I) Phi k hsigS
  let : TopologicalSpace (MetricTargetDomain (I := I) Phi k) :=
    metricTargetDomainTopology (I := I) Phi k
  let : ChartedSpace H (MetricTargetDomain (I := I) Phi k) :=
    metricTargetDomainChartedSpace (I := I) Phi k
  let : T2Space (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_t2 (I := I) Phi k
  let : IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_smooth (I := I) Phi k
  let : SigmaCompactSpace (MetricTargetDomain (I := I) Phi k) :=
    metric_target_domain_sigma_compact (I := I) Phi k hsigT
  let : SigmaCompactSpace (nestedSourceOpen (I := I) Phi k₀ k) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
        (nestedSourceOpen (I := I) Phi k₀ k).isOpen)
  let : SigmaCompactSpace (metricSourceOpenSubset (I := I) Phi k₀) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
        (metricSourceOpenSubset (I := I) Phi k₀).isOpen)
  intro x v
  simp only [zero_mul]
  let targetMetric := (X.obj (subseq k)).metric.restrictOpen
    (I := I) (metricTargetOpenSubset (I := I) Phi k)
  let sourceMetric := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetMetric
    (metricSourceTargetDiffeomorph (I := I) Phi k)
  let F := nestedSourceDiffeomorph (I := I) Phi k₀ k hkk
  change 0 ≤ ricciTensor (I := I)
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
      (sourceMetric.restrictOpen (I := I) (nestedSourceOpen (I := I) Phi k₀ k)) F)
      x v v
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback (I := I), DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen (I := I),
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback (I := I), DifferentialGeometry.Geometry.Curvature.RicciRestriction.ricciTensor_restrictOpen (I := I)]
  simpa only [zero_mul] using (hRic (subseq k) _ _)

end TransportedMetrics

section RicciLimit

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ}
  {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}

theorem ricciTensor_nonneg_of_metricDerivNorm_tendsto
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf : SmoothRiemannianMetric I M)
    (x : M) (v : TangentSpace I x)
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ a : ℕ, a ≤ 2 → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq k) gInf gInf x < ε)
    (hRic : ∀ k : ℕ, 0 ≤ ricciTensor (I := I) (gSeq k) x v v) :
    0 ≤ ricciTensor (I := I) gInf x v v := by
  exact ricciTensor_nonnegative_of_local_metric_jet_convergence (I := I)
    gSeq gInf gInf x v hconv (Filter.Eventually.of_forall hRic)

theorem fixedSourceLimitMetric_ricci_nonneg
    (C : CanonicalPointedRiemannianCGConverges (I := I) X L subseq Phi)
    (hRic : ∀ i : ℕ,
      let Y := X.obj i
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
        (I := I) Y.metric 0)
    (kSource : ℕ) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : T2Space L.M := L.t2
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    let U := metricSourceOpenSubset (I := I) Phi kSource
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
    DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
      (I := I) (fixedSourceLimitMetric (I := I) Phi kSource) 0 := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : T2Space L.M := L.t2
  let : SigmaCompactSpace L.M := L.sigmaCompact
  let U := metricSourceOpenSubset (I := I) Phi kSource
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  change DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
    (I := I) (fixedSourceLimitMetric (I := I) Phi kSource) 0
  intro xU vU
  simp only [zero_mul]
  let x : L.M := xU
  have hxCompact : IsCompact ({x} : Set L.M) := isCompact_singleton
  let gInf := fixedSourceLimitMetric (I := I) Phi kSource
  have hkSource : ∀ k : ℕ, kSource ≤ kSource + k := fun k => Nat.le_add_right _ k
  let gSeq : ℕ → SmoothRiemannianMetric I U := fun k =>
    transportedSourceMetric (I := I) Phi kSource (kSource + k) (hkSource k)
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ a : ℕ, a ≤ 2 → DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a (gSeq k) gInf gInf xU < ε := by
    intro ε hε
    obtain ⟨kε, hkε⟩ := C.converges ({x} : Set L.M) hxCompact 2 ε hε
    refine ⟨kε, fun k hk a ha => ?_⟩
    refine lt_of_le_of_lt
      (transportedSourceMetric_derivNorm_le (I := I) Phi kSource (kSource + k) 2 a
        (hkSource k) ha xU) ?_
    exact hkε (kSource + k) (hk.trans (Nat.le_add_left k kSource))
  have hRicSeq : ∀ k : ℕ, 0 ≤ ricciTensor (I := I) (gSeq k) xU vU vU := by
    intro k
    have hkRic := transportedSourceMetric_ricci_nonneg (I := I) Phi hRic
      kSource (kSource + k) (hkSource k)
    simpa only [zero_mul] using hkRic xU vU
  exact ricciTensor_nonneg_of_metricDerivNorm_tendsto
    (I := I) gSeq gInf xU vU hconv hRicSeq

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem ricciBoundedBelow_zero_of_open_restrictions
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, ∃ (U : TopologicalSpace.Opens M) (_hx : x ∈ U),
      DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
        (I := I) (g.restrictOpen (I := I) U) 0) :
    DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
      (I := I) g 0 := by
  apply DifferentialGeometry.Geometry.Comparison.BonnetMyers.ricciBoundedBelow_of_open_restrictions (I := I) (κ := 0)
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  exact ⟨U, hx, hU⟩

theorem ricciNonnegative_of_canonicalPointedLimit
    (C : CanonicalPointedRiemannianCGConverges (I := I) X L subseq Phi)
    (hRic : ∀ i : ℕ,
      let Y := X.obj i
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
        (I := I) Y.metric 0) :
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    letI : IsManifold I ∞ L.M := L.smooth
    letI : T2Space L.M := L.t2
    letI : SigmaCompactSpace L.M := L.sigmaCompact
    DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBoundedBelow
      (I := I) L.metric 0 := by
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  let : IsManifold I ∞ L.M := L.smooth
  let : T2Space L.M := L.t2
  let : SigmaCompactSpace L.M := L.sigmaCompact
  apply ricciBoundedBelow_zero_of_open_restrictions (I := I) L.metric
  intro x
  have hxCompact : IsCompact ({x} : Set L.M) := isCompact_singleton
  obtain ⟨kSource, hkSource⟩ := Phi.source_subset hxCompact
  have hxSource : x ∈ Phi.source kSource := hkSource kSource le_rfl (Set.mem_singleton x)
  let U := metricSourceOpenSubset (I := I) Phi kSource
  let hU : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  refine ⟨U, hxSource, ?_⟩
  let : SigmaCompactSpace U := hU
  have hRicU := fixedSourceLimitMetric_ricci_nonneg (I := I) C hRic kSource
  rw [fixedSourceLimitMetric_eq_restrictOpen (I := I)] at hRicU
  exact hRicU

end RicciLimit

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

set_option autoImplicit false

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem capturedPointedLimit_noncompact_ricciNonnegative_avrLower
    {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : ℕ → ℕ}
    {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : CanonicalPointedRiemannianCGConverges (I := I) X L subseq Phi)
    (capture : CapturesSourceBalls (I := I) X L subseq Phi)
    (hcomplete : Compactness.CheegerGromov.Pointed.SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      letI : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hRic : ∀ i : ℕ,
      let Y := X.obj i
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      RicciBoundedBelow (I := I) Y.metric 0)
    {v : ℝ} (hv : 0 < v)
    (hAVR : ∀ i : ℕ, ENNReal.ofReal v ≤
      pointedAsymptoticVolumeRatio (I := I) (X.obj i)) :
    (letI : TopologicalSpace L.M := L.topology;
      NoncompactSpace L.M) ∧
      (letI : TopologicalSpace L.M := L.topology
       letI : ChartedSpace H L.M := L.charted
       letI : IsManifold I ∞ L.M := L.smooth
       letI : T2Space L.M := L.t2
       letI : SigmaCompactSpace L.M := L.sigmaCompact
       RicciBoundedBelow (I := I) L.metric 0) ∧
      ENNReal.ofReal v ≤ pointedAsymptoticVolumeRatio (I := I) L := by
  have hvolume :=
    pointedAsymptoticVolumeRatio_lower_and_noncompact_of_source_AVR_real
      (I := I) C capture hcomplete hconnected hv hAVR
  have hcurvature :=
    ricciNonnegative_of_canonicalPointedLimit (I := I) C hRic
  exact ⟨hvolume.1, hcurvature, hvolume.2⟩

end DifferentialGeometry.Geometry.Comparison.Volume

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle Filter MeasureTheory Set TopologicalSpace
open _root_.Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Comparison.BonnetMyers
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff ENNReal _root_.Manifold _root_.Topology

universe u uE uH

section LocalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance pointedAvrLocalMMeasurable : MeasurableSpace M := borel M
private local instance pointedAvrLocalMBorel : BorelSpace M := ⟨rfl⟩
private local instance pointedAvrLocalNMeasurable : MeasurableSpace N := borel N
private local instance pointedAvrLocalNBorel : BorelSpace N := ⟨rfl⟩

omit [CompleteSpace E] in
private theorem pointedAvr_image_volume_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {A : Set M} (hA : MeasurableSet A) (hsource : A ⊆ F.source)
    {Q : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ x ∈ A, ∀ v : TangentSpace I x,
      h.inner (F x) (mfderiv I I (F : M → N) x v)
        (mfderiv I I (F : M → N) x v) ≤ Q * g.inner x v v) :
    riemannianVolumeMeasure (I := I) (M := N) h ((F : M → N) '' A) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g A := by
  exact DifferentialGeometry.Geometry.Metric.volume_image_le_of_quadratic_bound g h F hA hsource hQ hmetric

end LocalVolume

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
  {subseq : ℕ → ℕ} {Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq}

local instance pointedAvrTopology : TopologicalSpace L.M := L.topology
local instance pointedAvrCharted : ChartedSpace H L.M := L.charted
local instance pointedAvrSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedAvrT2 : T2Space L.M := L.t2
local instance pointedAvrSigmaCompact : SigmaCompactSpace L.M := L.sigmaCompact
private local instance pointedAvrTangentT2 : T2Space (TangentBundle I L.M) := L.t2TangentBundle
private local instance pointedAvrMeasurable : MeasurableSpace L.M := borel L.M
private local instance pointedAvrBorel : BorelSpace L.M := ⟨rfl⟩

theorem exists_pointed_buffered_ball_volume_le
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L)
    {s r epsilon delta : ℝ} (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hbuffer : (1 + epsilon) * s < r) (hdelta : 0 < delta) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      (let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
       let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
       let _ : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
       let _ : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
       let _ : SigmaCompactSpace (X.obj (subseq k)).M := (X.obj (subseq k)).sigmaCompact
       riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M) (X.obj (subseq k)).metric
           (riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint s) ≤
         ENNReal.ofReal (Real.sqrt ((1 + delta) ^ Module.finrank ℝ E)) *
           riemannianVolumeMeasure (I := I) (M := L.M) L.metric
             (riemannianBallOf L.metric L.basepoint r)) := by
  obtain ⟨hKcompact, kcap, hkcap⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_inverse_distance_control
      C hreference hcomplete s hs.le epsilon hepsilon
  let K := riemannianClosedBallOf L.metric L.basepoint ((1 + epsilon) * s)
  obtain ⟨kmetric, hkmetric⟩ :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
      C hreference K hKcompact delta hdelta
  refine ⟨max kcap kmetric, ?_⟩
  intro k hk
  let _ : TopologicalSpace (X.obj (subseq k)).M := (X.obj (subseq k)).topology
  let _ : ChartedSpace H (X.obj (subseq k)).M := (X.obj (subseq k)).charted
  let _ : IsManifold I ∞ (X.obj (subseq k)).M := (X.obj (subseq k)).smooth
  let _ : T2Space (X.obj (subseq k)).M := (X.obj (subseq k)).t2
  let _ : SigmaCompactSpace (X.obj (subseq k)).M := (X.obj (subseq k)).sigmaCompact
  let _ : MeasurableSpace (X.obj (subseq k)).M := borel (X.obj (subseq k)).M
  let _ : BorelSpace (X.obj (subseq k)).M := ⟨rfl⟩
  let F := Phi.partialDiffeomorph k
  let B := riemannianBallOf (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint s
  let A : Set L.M := F.source ∩ (F : L.M → (X.obj (subseq k)).M) ⁻¹' B
  have hcap := (hkcap k ((Nat.le_max_left _ _).trans hk)).1
  have hmetric := (hkmetric k ((Nat.le_max_right _ _).trans hk)).2
  have hBopen : IsOpen B :=
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
      (I := I) (X.obj (subseq k)).metric (X.obj (subseq k)).basepoint) continuous_const
  have hA : MeasurableSet A :=
    (F.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage F.open_source hBopen).measurableSet
  have hAsource : A ⊆ F.source := inter_subset_left
  have hAK : A ⊆ K := by
    intro x hx
    have hopen : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint (F x) < ENNReal.ofReal s := hx.2
    have hclosed : F x ∈ riemannianClosedBallOf (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint s := by
      change riemannianEDistOf (I := I) (X.obj (subseq k)).metric
        (X.obj (subseq k)).basepoint (F x) ≤ ENNReal.ofReal s
      exact hopen.le
    have hc := (hcap (F x) hclosed).2
    have hi : F.symm (F x) = x := F.left_inv' hx.1
    rwa [hi] at hc
  have hr : 0 < r := (mul_pos (by linarith : 0 < 1 + epsilon) hs).trans hbuffer
  have hAr : A ⊆ riemannianBallOf L.metric L.basepoint r := by
    intro x hx
    exact (hAK hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hbuffer)
  have himage : (F : L.M → (X.obj (subseq k)).M) '' A = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      have hopen : riemannianEDistOf (I := I) (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint y < ENNReal.ofReal s := hy
      have hclosed : y ∈ riemannianClosedBallOf (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint s := by
        change riemannianEDistOf (I := I) (X.obj (subseq k)).metric
          (X.obj (subseq k)).basepoint y ≤ ENNReal.ofReal s
        exact hopen.le
      have hyt : y ∈ F.target := (hcap y hclosed).1
      have hright : F (F.symm y) = y := F.right_inv' hyt
      refine ⟨F.symm y, ⟨F.toPartialEquiv.map_target hyt, ?_⟩, hright⟩
      change F (F.symm y) ∈ B
      rw [hright]
      exact hy
  have hquad : ∀ x ∈ A, ∀ v : TangentSpace I x,
      (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) ≤
        (1 + delta) * L.metric.inner x v v := by
    intro x hx v
    have herr := (abs_le.mp (hmetric x (hAK hx) v)).2
    change (X.obj (subseq k)).metric.inner (F x)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) -
      L.metric.inner x v v ≤ delta * L.metric.inner x v v at herr
    linarith
  have hv := pointedAvr_image_volume_le L.metric (X.obj (subseq k)).metric F
    hA hAsource (by linarith : 0 < 1 + delta) hquad
  rw [himage] at hv
  exact hv.trans (mul_le_mul_right (measure_mono hAr) _)

theorem asymptoticVolumeRatio_lower_of_pointed_metric_convergence
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L) (v : ℝ≥0∞)
    (hsource : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
      let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
      let _ : T2Space (X.obj i).M := (X.obj i).t2
      let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
      v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) (X.obj i).metric (X.obj i).basepoint) :
    v ≤ DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio (I := I) L.metric L.basepoint := by
  let n := Module.finrank ℝ E
  let omega := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume n
  have hden0 (r : ℝ) (hr : 0 < r) : omega * ENNReal.ofReal (r ^ n) ≠ 0 :=
    mul_ne_zero (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos n).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
  have hdentop (r : ℝ) : omega * ENNReal.ofReal (r ^ n) ≠ ⊤ :=
    ENNReal.mul_ne_top (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n) ENNReal.ofReal_ne_top
  change v ≤ ⨅ (r : ℝ) (_ : 0 < r), DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio L.metric L.basepoint r
  refine le_iInf fun r => le_iInf fun hr => ?_
  change v ≤ riemannianVolumeMeasure (I := I) (M := L.M) L.metric
    (riemannianBallOf L.metric L.basepoint r) / (omega * ENNReal.ofReal (r ^ n))
  apply (ENNReal.le_div_iff_mul_le (Or.inl (hden0 r hr)) (Or.inl (hdentop r))).2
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
  have hpow : Tendsto (fun j => ENNReal.ofReal ((s j) ^ n)) atTop
      (𝓝 (ENNReal.ofReal (r ^ n))) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hs.pow n)
  have hden := ENNReal.Tendsto.const_mul (a := omega) hpow
    (Or.inr (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top n))
  have hleft := ENNReal.Tendsto.const_mul (a := v) hden (Or.inl (hden0 r hr))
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
        riemannianVolumeMeasure (I := I) (M := L.M) L.metric
          (riemannianBallOf L.metric L.basepoint r))
      atTop (𝓝 (riemannianVolumeMeasure (I := I) (M := L.M) L.metric
        (riemannianBallOf L.metric L.basepoint r))) := by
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
      _ < r := (div_lt_iff₀ h1).2 (by nlinarith)
  obtain ⟨k0, hk0⟩ := exists_pointed_buffered_ball_volume_le C hreference hcomplete
    hsj he hbuffer he
  let _ : TopologicalSpace (X.obj (subseq k0)).M := (X.obj (subseq k0)).topology
  let _ : ChartedSpace H (X.obj (subseq k0)).M := (X.obj (subseq k0)).charted
  let _ : IsManifold I ∞ (X.obj (subseq k0)).M := (X.obj (subseq k0)).smooth
  let _ : T2Space (X.obj (subseq k0)).M := (X.obj (subseq k0)).t2
  let _ : SigmaCompactSpace (X.obj (subseq k0)).M := (X.obj (subseq k0)).sigmaCompact
  have hratio : v ≤ DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio (X.obj (subseq k0)).metric
      (X.obj (subseq k0)).basepoint (s j) :=
    (hsource (subseq k0)).trans
      (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_le_ratio (X.obj (subseq k0)).metric
        (X.obj (subseq k0)).basepoint hsj)
  have hraw : v * (omega * ENNReal.ofReal ((s j) ^ n)) ≤
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k0)).M) (X.obj (subseq k0)).metric
        (riemannianBallOf (X.obj (subseq k0)).metric (X.obj (subseq k0)).basepoint (s j)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (hden0 (s j) hsj))
      (Or.inl (hdentop (s j)))).1 hratio
  exact hraw.trans (hk0 k0 le_rfl)

end Pointed

end DifferentialGeometry.Geometry.Comparison.Volume

end
