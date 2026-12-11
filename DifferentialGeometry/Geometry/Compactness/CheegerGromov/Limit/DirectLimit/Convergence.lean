module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.DirectLimit.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.DirectLimit


open scoped _root_.Manifold ContDiff

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {A : ℕ → Type u} [∀ k, TopologicalSpace (A k)] [∀ k, ChartedSpace H (A k)]
  [∀ k, IsManifold I ∞ (A k)] [∀ k, Nonempty (A k)]
  [∀ k, SigmaCompactSpace (A k)] [∀ k, T2Space (A k)]

def limitPointedRiemannianConvergence
    (S : SmoothSeqSystem I A) (O₀ : A 0)
    (gSeq gLim : ∀ k, SmoothRiemannianMetric I (A k))
    (hgLim : S.MetricCocycle gLim)
    (hstage : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ K : Set (A k), IsCompact K →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p (gSeq k) (gLim k) (gLim k) < ε) :
    CheegerGromov.Pointed.Convergence.PointedRiemannianConverges (I := I)
      (factorSeq S O₀ gSeq) (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim) id
      (limitConvergenceMapsOf S O₀ gSeq gLim hgLim) := by
  let Φ := limitConvergenceMapsOf S O₀ gSeq gLim hgLim
  have hσsource : ∀ k : ℕ,
      letI : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
        (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).topology
      IsSigmaCompact (Φ.source k) := by
    intro k
    let : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).topology
    let : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).charted
    let : SigmaCompactSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
      (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).sigmaCompact
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Φ.source_open k)
  have hσtarget : ∀ k : ℕ,
      letI : TopologicalSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
        ((factorSeq S O₀ gSeq).obj (id k)).topology
      IsSigmaCompact (Φ.target k) := by
    intro k
    let : TopologicalSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
      ((factorSeq S O₀ gSeq).obj (id k)).topology
    let : ChartedSpace H ((factorSeq S O₀ gSeq).obj (id k)).M :=
      ((factorSeq S O₀ gSeq).obj (id k)).charted
    let : SigmaCompactSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
      ((factorSeq S O₀ gSeq).obj (id k)).sigmaCompact
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Φ.target_open k)
  let refMetric : ∀ k : ℕ,
      letI : TopologicalSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
        CheegerGromov.Pointed.Convergence.metricSourceDomainTopology (I := I) Φ k
      letI : ChartedSpace H (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
        CheegerGromov.Pointed.Convergence.metricSourceDomainChartedSpace (I := I) Φ k
      letI : IsManifold I ∞ (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
        CheegerGromov.Pointed.Convergence.metric_source_domain_smooth (I := I) Φ k
      SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) := fun k => by
    letI : TopologicalSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
      CheegerGromov.Pointed.Convergence.metricSourceDomainTopology (I := I) Φ k
    letI : ChartedSpace H (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
      CheegerGromov.Pointed.Convergence.metricSourceDomainChartedSpace (I := I) Φ k
    letI : IsManifold I ∞ (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
      CheegerGromov.Pointed.Convergence.metric_source_domain_smooth (I := I) Φ k
    letI : SigmaCompactSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
      CheegerGromov.Pointed.Convergence.metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
    letI : T2Space (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
      CheegerGromov.Pointed.Convergence.metric_source_domain_t2 (I := I) Φ k
    exact (S.limitMetric gLim hgLim).restrictOpen (I := I) (CheegerGromov.Pointed.Convergence.metricSourceOpenSubset (I := I) Φ k)
  refine CheegerGromov.Pointed.Convergence.PointedRiemannianConverges.ofRestrictPullback (I := I)
    Φ hσsource refMetric ?_
  intro K hK p ε hε
  obtain ⟨kSource, hkSource⟩ := Φ.source_subset hK
  obtain ⟨kConvergence, hkConvergence⟩ := hstage ε hε p
  refine ⟨max kSource kConvergence, fun k hk => ?_⟩
  have hkS : kSource ≤ k := le_trans (Nat.le_max_left kSource kConvergence) hk
  have hkC : kConvergence ≤ k := le_trans (Nat.le_max_right kSource kConvergence) hk
  let : TopologicalSpace (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).topology
  let : ChartedSpace H (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M :=
    (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).charted
  let : TopologicalSpace ((factorSeq S O₀ gSeq).obj (id k)).M :=
    ((factorSeq S O₀ gSeq).obj (id k)).topology
  let : ChartedSpace H ((factorSeq S O₀ gSeq).obj (id k)).M :=
    ((factorSeq S O₀ gSeq).obj (id k)).charted
  let : TopologicalSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricSourceDomainTopology (I := I) Φ k
  let : ChartedSpace H (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricSourceDomainChartedSpace (I := I) Φ k
  let : T2Space (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_source_domain_t2 (I := I) Φ k
  let : IsManifold I ∞ (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_source_domain_smooth (I := I) Φ k
  let : SigmaCompactSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
  let : TopologicalSpace (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricTargetDomainTopology (I := I) Φ k
  let : ChartedSpace H (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricTargetDomainChartedSpace (I := I) Φ k
  let : T2Space (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_target_domain_t2 (I := I) Φ k
  let : IsManifold I ∞ (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_target_domain_smooth (I := I) Φ k
  let : SigmaCompactSpace (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_target_domain_sigma_compact (I := I) Φ k (hσtarget k)
  let F := CheegerGromov.Pointed.Convergence.metricSourceTargetDiffeomorph (I := I) Φ k
  let targetSigma : SigmaCompactSpace (CheegerGromov.Pointed.Convergence.metricTargetOpenSubset (I := I) Φ k) := by
    change SigmaCompactSpace (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k)
    exact CheegerGromov.Pointed.Convergence.metric_target_domain_sigma_compact (I := I) Φ k (hσtarget k)
  let targetT2 : T2Space (CheegerGromov.Pointed.Convergence.metricTargetOpenSubset (I := I) Φ k) := by
    change T2Space (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k)
    exact CheegerGromov.Pointed.Convergence.metric_target_domain_t2 (I := I) Φ k
  let sourceMetric : SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    (S.limitMetric gLim hgLim).restrictOpen (I := I) (CheegerGromov.Pointed.Convergence.metricSourceOpenSubset (I := I) Φ k)
  let targetSeq : SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    (gSeq k).restrictOpen (I := I) (CheegerGromov.Pointed.Convergence.metricTargetOpenSubset (I := I) Φ k)
  let targetLim : SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    (gLim k).restrictOpen (I := I) (CheegerGromov.Pointed.Convergence.metricTargetOpenSubset (I := I) Φ k)
  have hlim : sourceMetric = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetLim F := by
    have metric_ext : ∀ (g₁ g₂ : SmoothRiemannianMetric I
        (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k)),
        (∀ (x : CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) (v w : TangentSpace I x),
          g₁.inner x v w = g₂.inner x v w) → g₁ = g₂ := by
      intro g₁ g₂ h
      obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g₁
      obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g₂
      have hi : i₁ = i₂ :=
        funext fun x => ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => h x v w
      subst hi
      rfl
    apply metric_ext
    intro x v w
    let inclS : CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k →
        (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M := Subtype.val
    have hsrc : sourceMetric.inner x v w =
        (S.limitMetric gLim hgLim).inner (x : (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M)
          (mfderiv I I inclS x v) (mfderiv I I inclS x w) := by
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    have htgt :
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetLim F).inner x v w =
          (gLim k).inner
            (F x).1
            (mfderiv I I F x v)
            (mfderiv I I F x w) := by
      dsimp only [targetLim]
      rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
        SmoothRiemannianMetric.restrictOpen_inner]
    rw [hsrc, htgt]
    rw [S.limitMetric_of_mem gLim hgLim k x.2]
    rw [CheegerGromov.Pointed.Convergence.metric_source_target_diffeomorph_mfderiv (I := I) Φ k x v,
      CheegerGromov.Pointed.Convergence.metric_source_target_diffeomorph_mfderiv (I := I) Φ k x w]
    simp only [inclS, mfderiv_subtype_val_apply]
    let z : (pointedDirectLimitOfMetricCocycle S O₀ gLim hgLim).M := x
    have hFx : (F x).1 =
        Function.invFun (S.toSeqSystem.incl k) z := by
      calc
        (F x).1 = Φ.map k z :=
          CheegerGromov.Pointed.Convergence.metric_source_target_diffeomorph_apply (I := I) Φ k x
        _ = Function.invFun (S.toSeqSystem.incl k) z := rfl
    have hmapv : mfderiv I I (Φ.map k) z v =
        mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z v := by
      rfl
    have hmapw : mfderiv I I (Φ.map k) z w =
        mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z w := by
      rfl
    rw [hFx, hmapv, hmapw]
  change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I)
      (CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) p
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetSeq F)
      sourceMetric sourceMetric < ε
  rw [hlim, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNormSupOn_pullback_image (I := I)]
  have hKsource : IsCompact (CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) :=
    CheegerGromov.Pointed.Convergence.metric_source_compact_set_is_compact (I := I) Φ k hK (hkSource k hkS)
  have hKtarget : IsCompact (F '' CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) :=
    hKsource.image F.continuous
  let stageVal : CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k → A k := by
    change {x : A k // x ∈ Set.univ} → A k
    exact Subtype.val
  let stageSet : Set (A k) :=
    stageVal '' (F '' CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K)
  have hvalCont : Continuous stageVal := by
    dsimp only [stageVal]
    exact continuous_subtype_val
  have hKstage : IsCompact stageSet := hKtarget.image hvalCont
  calc
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I)
        (F '' CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) p targetSeq targetLim targetLim =
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) stageSet p (gSeq k) (gLim k) (gLim k) := by
          dsimp only [targetSeq, targetLim]
          dsimp only [stageSet, stageVal]
          exact @DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen E inferInstance inferInstance
            inferInstance inferInstance H inferInstance I
            (A k) inferInstance inferInstance inferInstance inferInstance
            (gSeq k) (gLim k) (gLim k) (CheegerGromov.Pointed.Convergence.metricTargetOpenSubset (I := I) Φ k)
            targetSigma targetT2 (F '' CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) p
    _ < ε := hkConvergence k hkC stageSet hKstage

end


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.DirectLimit
