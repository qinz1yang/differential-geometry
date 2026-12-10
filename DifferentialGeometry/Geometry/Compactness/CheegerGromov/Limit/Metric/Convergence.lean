module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.DirectLimit.Convergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Estimates
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Tail

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric


open scoped _root_.Manifold ContDiff
open Set _root_.Topology TopologicalSpace

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
  [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]

section ApproxData

open _root_.Bundle

variable [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
variable [∀ j, IsRiemannianManifold I (M j)]
variable [NeZero (Module.finrank ℝ E)]

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
def ambientPointedRiemannianConvergence
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (S : SmoothSeqSystem I (fun n => U n)) (O₀ : U 0)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hgInf : S.MetricCocycle gInf)
    (hstage : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ K : Set (U k), IsCompact K →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p
          ((g (j₀ + k)).restrictOpen (I := I) (U k))
          (gInf k) (gInf k) < ε) :
    CheegerGromov.Pointed.Convergence.PointedRiemannianConverges (I := I)
      (BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g)
      (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf) id
      (BallSystem.chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf) := by
  let Φ := BallSystem.chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
  have hσsource : ∀ k : ℕ,
      letI : TopologicalSpace (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
        (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
      IsSigmaCompact (Φ.source k) := by
    intro k
    let _ : TopologicalSpace (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
      (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
    let _ : ChartedSpace H (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
      (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).charted
    let _ : SigmaCompactSpace (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
      (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).sigmaCompact
    exact DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (Φ.source_open k)
  have hσtarget : ∀ k : ℕ,
      letI : TopologicalSpace
          ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
        ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
      IsSigmaCompact (Φ.target k) := by
    intro k
    let _ : TopologicalSpace
        ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
      ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
    let _ : ChartedSpace H
        ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
      ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).charted
    let _ : SigmaCompactSpace
        ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
      ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).sigmaCompact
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
    exact (S.limitMetric gInf hgInf).restrictOpen (I := I) (CheegerGromov.Pointed.Convergence.metricSourceOpenSubset (I := I) Φ k)
  refine CheegerGromov.Pointed.Convergence.PointedRiemannianConverges.ofRestrictPullback (I := I)
    Φ hσsource refMetric ?_
  intro K hK p ε hε
  obtain ⟨kSource, hkSource⟩ := Φ.source_subset hK
  obtain ⟨kConvergence, hkConvergence⟩ := hstage ε hε p
  refine ⟨max kSource kConvergence, fun k hk => ?_⟩
  have hkS : kSource ≤ k := le_trans (Nat.le_max_left kSource kConvergence) hk
  have hkC : kConvergence ≤ k := le_trans (Nat.le_max_right kSource kConvergence) hk
  let _ : TopologicalSpace (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
  let _ : ChartedSpace H (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).charted
  let _ : TopologicalSpace
      ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
  let _ : ChartedSpace H
      ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).charted
  let _ : TopologicalSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricSourceDomainTopology (I := I) Φ k
  let _ : ChartedSpace H (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricSourceDomainChartedSpace (I := I) Φ k
  let _ : T2Space (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_source_domain_t2 (I := I) Φ k
  let _ : IsManifold I ∞ (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_source_domain_smooth (I := I) Φ k
  let _ : SigmaCompactSpace (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_source_domain_sigma_compact (I := I) Φ k (hσsource k)
  let _ : TopologicalSpace (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricTargetDomainTopology (I := I) Φ k
  let _ : ChartedSpace H (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metricTargetDomainChartedSpace (I := I) Φ k
  let _ : T2Space (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_target_domain_t2 (I := I) Φ k
  let _ : IsManifold I ∞ (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_target_domain_smooth (I := I) Φ k
  let _ : SigmaCompactSpace (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) :=
    CheegerGromov.Pointed.Convergence.metric_target_domain_sigma_compact (I := I) Φ k (hσtarget k)
  let F := CheegerGromov.Pointed.Convergence.metricSourceTargetDiffeomorph (I := I) Φ k
  let sourceMetric : SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricSourceDomain (I := I) Φ k) :=
    (S.limitMetric gInf hgInf).restrictOpen (I := I) (CheegerGromov.Pointed.Convergence.metricSourceOpenSubset (I := I) Φ k)
  let targetSeq : SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) := by
    change SmoothRiemannianMetric I (U k)
    exact (g (j₀ + k)).restrictOpen (I := I) (U k)
  let targetLim : SmoothRiemannianMetric I (CheegerGromov.Pointed.Convergence.MetricTargetDomain (I := I) Φ k) := by
    change SmoothRiemannianMetric I (U k)
    exact gInf k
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
        (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M := Subtype.val
    have hsrc : sourceMetric.inner x v w =
        (S.limitMetric gInf hgInf).inner
          (x : (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M)
          (mfderiv I I inclS x v) (mfderiv I I inclS x w) := by
      rw [SmoothRiemannianMetric.restrictOpen_inner,
        mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    have htgt :
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetLim F).inner x v w =
          (gInf k).inner (F x : U k)
            (mfderiv I I F x v) (mfderiv I I F x w) := by
      dsimp only [targetLim]
      rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
      rfl
    rw [hsrc, htgt]
    rw [S.limitMetric_of_mem gInf hgInf k x.2]
    rw [CheegerGromov.Pointed.Convergence.metric_source_target_diffeomorph_mfderiv (I := I) Φ k x v,
      CheegerGromov.Pointed.Convergence.metric_source_target_diffeomorph_mfderiv (I := I) Φ k x w]
    simp only [inclS, mfderiv_subtype_val_apply]
    let z : (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M := x
    have hxSource : z ∈ (S.inclPartialDiffeo k).source := by
      change z ∈ Set.range (S.toSeqSystem.incl k)
      exact x.2
    have hFx : (F x : U k) = Function.invFun (S.toSeqSystem.incl k) z := by
      apply Subtype.ext
      have hmapPoint : Φ.map k z =
          ((Function.invFun (S.toSeqSystem.incl k) z : U k) : M (j₀ + k)) := rfl
      exact (CheegerGromov.Pointed.Convergence.metric_source_target_diffeomorph_apply (I := I) Φ k x).trans hmapPoint
    have hmapv : mfderiv I I (Φ.map k) z v =
        mfderiv I I
          (S.inclPartialDiffeo k : (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → U k)
          z v := by
      change mfderiv I I
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo k) rfl :
          (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → M (j₀ + k)) z v = _
      exact DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_liftTargetOpen
        (S.inclPartialDiffeo k) rfl hxSource v
    have hmapw : mfderiv I I (Φ.map k) z w =
        mfderiv I I
          (S.inclPartialDiffeo k : (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → U k)
          z w := by
      change mfderiv I I
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo k) rfl :
          (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M → M (j₀ + k)) z w = _
      exact DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_liftTargetOpen
        (S.inclPartialDiffeo k) rfl hxSource w
    rw [hFx, hmapv, hmapw]
    rfl
  change DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I)
      (CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) p
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) targetSeq F)
      sourceMetric sourceMetric < ε
  rw [hlim, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNormSupOn_pullback_image (I := I)]
  have hKsource : IsCompact (CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) :=
    CheegerGromov.Pointed.Convergence.metric_source_compact_set_is_compact (I := I) Φ k hK (hkSource k hkS)
  have hKtarget : IsCompact (F '' CheegerGromov.Pointed.Convergence.metricSourceCompactSet (I := I) Φ k K) :=
    hKsource.image F.continuous
  with_unfolding_all
    exact hkConvergence k hkC _ hKtarget

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
def chainPointedRiemannianConvergence
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
        (U (n + 1) : Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hstep : ∀ n,
      let F : U n → U (n + 1) := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : U n) (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
          (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (U n).isOpen)
        ∀ l q : ℕ, q ≤ p → ∀ x : U n,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
            (BallSystem.chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) x ≤ ε)
    (O₀ : U 0) :
    let S := BallSystem.chainBallSystem (I := I) j₀ U Ψ hU hmap
    let gSeq : ∀ n, SmoothRiemannianMetric I (U n) := fun n =>
      BallSystem.chainPullbackSeq (I := I) Ψ g (U n) (hU n) 0
    let hgInf : S.MetricCocycle gInf :=
      BallSystem.chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
    CheegerGromov.Pointed.Convergence.PointedRiemannianConverges (I := I)
      (CheegerGromov.Limit.DirectLimit.factorSeq S O₀ gSeq) (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf) id
      (CheegerGromov.Limit.DirectLimit.limitConvergenceMapsOf S O₀ gSeq gInf hgInf) := by
  let S := BallSystem.chainBallSystem (I := I) j₀ U Ψ hU hmap
  let gSeq : ∀ n, SmoothRiemannianMetric I (U n) := fun n =>
    BallSystem.chainPullbackSeq (I := I) Ψ g (U n) (hU n) 0
  let hgInf : S.MetricCocycle gInf :=
    BallSystem.chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
  apply CheegerGromov.Limit.DirectLimit.limitPointedRiemannianConvergence (I := I) S O₀ gSeq gInf hgInf
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := BallSystem.chain_pullback_metric_deriv_norm_sup_lt
    (I := I) j₀ U Ψ g hU gInf hclose ε hε p
  refine ⟨n₀, fun n hn K _ => ?_⟩
  simpa only [gSeq] using hn₀ n hn 0 K

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
def chainAmbientPointedRiemannianConvergence
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) '' (U n : Set (M (j₀ + n))) ⊆
        (U (n + 1) : Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hstep : ∀ n,
      let F : U n → U (n + 1) := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : U n) (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
          (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (U n).isOpen)
        ∀ l q : ℕ, q ≤ p → ∀ x : U n,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
            (BallSystem.chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) x ≤ ε)
    (O₀ : U 0) :
    let S := BallSystem.chainBallSystem (I := I) j₀ U Ψ hU hmap
    let hgInf : S.MetricCocycle gInf :=
      BallSystem.chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
    CheegerGromov.Pointed.Convergence.PointedRiemannianConverges (I := I)
      (BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g)
      (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf) id
      (BallSystem.chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf) := by
  let S := BallSystem.chainBallSystem (I := I) j₀ U Ψ hU hmap
  let hgInf : S.MetricCocycle gInf :=
    BallSystem.chain_metric_cocycle (I := I) j₀ U Ψ hU hmap gInf hstep
  apply ambientPointedRiemannianConvergence (I := I) j₀ U S O₀ g gInf hgInf
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := BallSystem.chain_pullback_metric_deriv_norm_sup_lt
    (I := I) j₀ U Ψ g hU gInf hclose ε hε p
  refine ⟨n₀, fun n hn K _ => ?_⟩
  rw [← BallSystem.chain_pullback_zero (I := I) Ψ g (U n) (hU n)]
  exact hn₀ n hn 0 K

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
def tailAmbientPointedRiemannianConvergence
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (hbase : ∀ j, (Ψ j : M j → M (j + 1)) (b j) = b (j + 1))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hnorm : ∀ j (x : M j) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g j).inner x v v)))
    (j₀ : ℕ)
    (D₀ : ∀ n k, ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ (j₀ + n))) (1 / 2) 0
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) k)
      (g (j₀ + n)) (g ((j₀ + n) + k)))
    (hU : ∀ n k,
      (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (hmap : ∀ n,
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1 :
        M (j₀ + n) → M (j₀ + (n + 1))) ''
          (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :
          Set (M (j₀ + (n + 1)))))
    (gInf : ∀ n, SmoothRiemannianMetric I
      (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)))
    (hstep : ∀ n,
      let F : BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) →
          BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + (n + 1)) :=
        DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap
          (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) 1) (hmap n)
      ∀ (x : BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n))
        (v w : TangentSpace I x),
        (gInf n).inner x v w =
          (gInf (n + 1)).inner (F x)
            (mfderiv I I F x v) (mfderiv I I F x w))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace
            (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
              (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)).isOpen)
        ∀ l q : ℕ, q ≤ p →
          ∀ x : BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n),
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
              (BallSystem.chainPullbackSeq (I := I) Ψ g
                (BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) (hU n) l)
              (gInf n) (gInf n) x ≤ ε) :
    letI : ∀ n, Nonempty (BallSystem.tailBallOpen b j₀ n) := fun n => BallSystem.tail_ball_nonempty b j₀ n
    letI : ∀ n, SigmaCompactSpace (BallSystem.tailBallOpen b j₀ n) := fun n =>
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (BallSystem.tailBallOpen b j₀ n).isOpen)
    let S := BallSystem.tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
    let gTail := BallSystem.tailMetric (I := I) b j₀ gInf
    let hgTail : S.MetricCocycle gTail :=
      BallSystem.tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
    CheegerGromov.Pointed.Convergence.PointedRiemannianConverges (I := I)
      (BallSystem.chainAmbientSeq (I := I) j₀ (BallSystem.tailBallOpen b j₀) S (BallSystem.tailCenter b j₀ 0) g)
      (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S (BallSystem.tailCenter b j₀ 0) gTail hgTail) id
      (BallSystem.chainAmbientMaps (I := I) j₀ (BallSystem.tailBallOpen b j₀) S
        (BallSystem.tailCenter b j₀ 0) g gTail hgTail) := by
  letI : ∀ n, Nonempty (BallSystem.tailBallOpen b j₀ n) := fun n => BallSystem.tail_ball_nonempty b j₀ n
  letI : ∀ n, SigmaCompactSpace (BallSystem.tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (BallSystem.tailBallOpen b j₀ n).isOpen)
  let S := BallSystem.tailBallSystem (I := I) b Ψ hbase g hnorm j₀ D₀
  let gTail := BallSystem.tailMetric (I := I) b j₀ gInf
  let hgTail : S.MetricCocycle gTail :=
    BallSystem.tail_ball_system_metric_cocycle (I := I) b Ψ hbase g hnorm j₀ D₀ hU hmap gInf hstep
  apply ambientPointedRiemannianConvergence (I := I) j₀ (BallSystem.tailBallOpen b j₀) S
    (BallSystem.tailCenter b j₀ 0) g gTail hgTail
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := BallSystem.tail_metric_deriv_norm_sup_lt (I := I) b j₀ Ψ g hU gInf hclose ε hε p
  exact ⟨n₀, fun n hn K _ => hn₀ n hn K⟩

end ApproxData


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric
