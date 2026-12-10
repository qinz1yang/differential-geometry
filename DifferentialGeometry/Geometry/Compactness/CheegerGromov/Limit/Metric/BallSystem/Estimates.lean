module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Pullback
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem


open scoped _root_.Manifold ContDiff BigOperators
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

omit [NeZero (Module.finrank ℝ E)] in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] [I.Boundaryless] in
theorem chain_prefix_metric_cov_deriv_norm_le
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    {j a b : ℕ} {K : Set (M (j + a))} (U : Opens (M j))
    (hpre : (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a).source)
    (hnext : (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j + a) b).source)
    (hUK : (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ K)
    (hfull : (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc (I := I) (Mf := M) Ψ j a b).source)
    (gMid : SmoothRiemannianMetric I (M (j + a)))
    (g : SmoothRiemannianMetric I (M ((j + a) + b)))
    {ε : ℝ} {p q : ℕ}
    (D : ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := I) K ε p
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j + a) b : M (j + a) → M ((j + a) + b))
      gMid g)
    (hq1 : 1 ≤ q) (hqp : q ≤ p) (x : U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc (I := I) (Mf := M) Ψ j a b) U hfull g)
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a) U hpre gMid) x ≤ ε := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let Φ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a
  let Θ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j + a) b
  let A := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc (I := I) (Mf := M) Ψ j a b
  have htrans : (U : Set (M j)) ⊆ (_root_.PartialDiffeomorph.trans (I := I) Φ Θ).source :=
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.subset_trans_source Φ Θ U hpre hnext
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_congr A (_root_.PartialDiffeomorph.trans (I := I) Φ Θ) U hfull htrans g
    (fun x _ => congrFun (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc_eq (I := I) (Mf := M) Ψ j a b) x)]
  exact ApproximateIsometry.MetricApproximation.trans_pullback_metric_cov_deriv_norm_le
    Φ Θ U hpre hnext hUK gMid g D hq1 hqp x

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem chain_limit_metric_deriv_norm_le
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    {j : ℕ}
    (U : Opens (M j))
    (hUball : (U : Set (M j)) = Metric.ball (b j) ((2 : ℝ) ^ j))
    (hU : ∀ l, (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j l).source)
    {δ : ℝ} {p : ℕ}
    (D : ∀ l, ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
      (Metric.closedBall (b j) ((2 : ℝ) ^ j)) δ p
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j l) (g j) (g (j + l)))
    (ρ : ℕ → ℕ)
    (gInf : SmoothRiemannianMetric I U)
    (hconv :
      letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
      DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts (I := I)
        (fun k => chainPullbackSeq (I := I) Ψ g U hU (ρ k)) gInf
        ((g j).restrictOpen (I := I) U))
    {q : ℕ} (hqp : q ≤ p) (x : U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q gInf ((g j).restrictOpen (I := I) U)
      ((g j).restrictOpen (I := I) U) x ≤ δ := by
  let _ := (inferInstance : (∀ (j : ℕ), SigmaCompactSpace (M j)))
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  apply DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts.metric_deriv_norm_le (I := I)
    (fun k => chainPullbackSeq (I := I) Ψ g U hU (ρ k)) gInf
    ((g j).restrictOpen (I := I) U) ((g j).restrictOpen (I := I) U) hconv
  intro k
  have hUK : (U : Set (M j)) ⊆ Metric.closedBall (b j) ((2 : ℝ) ^ j) := by
    intro y hy
    rw [hUball] at hy
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le
  simpa only [chainPullbackSeq] using
    ApproximateIsometry.MetricApproximation.pullback_metric_deriv_norm_le (I := I)
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j (ρ k)) U (hU (ρ k)) hUK
      (g j) (g (j + ρ k)) (D (ρ k)).forward hqp x

omit [NeZero (Module.finrank ℝ E)] in
omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] [I.Boundaryless] in
theorem chain_prefix_metric_zero_cov_deriv_norm_le
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    {j a b : ℕ} {K : Set (M (j + a))} (U : Opens (M j))
    (hpre : (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a).source)
    (hnext : (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j + a) b).source)
    (hUK : (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a : M j → M (j + a)) ''
      (U : Set (M j)) ⊆ K)
    (hfull : (U : Set (M j)) ⊆ (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc (I := I) (Mf := M) Ψ j a b).source)
    (gMid : SmoothRiemannianMetric I (M (j + a)))
    (g : SmoothRiemannianMetric I (M ((j + a) + b)))
    {ε : ℝ} {p : ℕ}
    (D : ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := I) K ε p
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j + a) b : M (j + a) → M ((j + a) + b))
      gMid g)
    (hε : ε ≤ 1 / 2) (x : U) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) 0
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc (I := I) (Mf := M) Ψ j a b) U hfull g)
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a) U hpre gMid) x ≤
      2 * Real.sqrt (Module.finrank ℝ E : ℝ) := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let Φ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ j a
  let Θ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j + a) b
  let A := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc (I := I) (Mf := M) Ψ j a b
  have htrans : (U : Set (M j)) ⊆ (_root_.PartialDiffeomorph.trans (I := I) Φ Θ).source :=
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.subset_trans_source Φ Θ U hpre hnext
  rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_congr A (_root_.PartialDiffeomorph.trans (I := I) Φ Θ) U hfull htrans g
    (fun x _ => congrFun (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainCompAssoc_eq (I := I) (Mf := M) Ψ j a b) x)]
  exact ApproximateIsometry.MetricApproximation.trans_pullback_metric_zero_cov_deriv_norm_le
    Φ Θ U hpre hnext hUK gMid g D hε x

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)]
  [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [∀ (j : ℕ), SigmaCompactSpace (M j)] in
theorem chain_pullback_metric_deriv_norm_sup_lt
    (j₀ : ℕ)
    (U : ∀ n, Opens (M (j₀ + n)))
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k, (U n : Set (M (j₀ + n))) ⊆
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        ∀ l q : ℕ, q ≤ p → ∀ x : U n,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
            (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) x ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        ∀ l : ℕ, ∀ K : Set (U n),
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p
            (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
            (gInf n) (gInf n) < ε := by
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := hclose (ε / 2) (by linarith) p
  refine ⟨n₀, fun n hn => ?_⟩
  intro l K
  exact lt_of_le_of_lt
    (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) K p
      (chainPullbackSeq (I := I) Ψ g (U n) (hU n) l)
      (gInf n) (gInf n) (ε / 2) (by linarith)
      (fun q hqp x _ => hn₀ n hn l q hqp x)) (by linarith)

omit [∀ j, RiemannianBundle (fun x : M j => TangentSpace I x)]
  [∀ j, IsRiemannianManifold I (M j)] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem tail_metric_deriv_norm_sup_lt
    (b : ∀ j, M j) (j₀ : ℕ)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (hU : ∀ n k,
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n) : Set (M (j₀ + n))) ⊆
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (j₀ + n) k).source)
    (gInf : ∀ n, SmoothRiemannianMetric I
      (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace
            (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
              (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)).isOpen)
        ∀ l q : ℕ, q ≤ p →
          ∀ x : ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n),
            DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
              (chainPullbackSeq (I := I) Ψ g
                (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) (hU n) l)
              (gInf n) (gInf n) x ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n : ℕ, n₀ ≤ n →
        letI : SigmaCompactSpace
            (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I
              (ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)).isOpen)
        letI : SigmaCompactSpace (tailBallOpen b j₀ n) :=
          isSigmaCompact_iff_sigmaCompactSpace.mp
            (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (tailBallOpen b j₀ n).isOpen)
        ∀ K : Set (tailBallOpen b j₀ n),
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn (I := I) K p
            ((g (j₀ + n)).restrictOpen (I := I) (tailBallOpen b j₀ n))
            (tailMetric (I := I) b j₀ gInf n)
            (tailMetric (I := I) b j₀ gInf n) < ε := by
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := hclose (ε / 2) (by linarith) p
  refine ⟨n₀, fun n hn => ?_⟩
  let U := ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)
  let V := tailBallOpen b j₀ n
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  intro K
  refine lt_of_le_of_lt
    (DifferentialGeometry.Geometry.Metric.Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) K p
      ((g (j₀ + n)).restrictOpen (I := I) V)
      (tailMetric (I := I) b j₀ gInf n)
      (tailMetric (I := I) b j₀ gInf n) (ε / 2) (by linarith) ?_) (by linarith)
  intro q hqp x _hxK
  let inc : V → U := Opens.inclusion (tail_ball_le_large b j₀ n)
  have hbig := hn₀ n hn 0 q hqp (inc x)
  rw [chain_pullback_zero (I := I) Ψ g U (hU n)] at hbig
  calc
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
        ((g (j₀ + n)).restrictOpen (I := I) V)
        (tailMetric (I := I) b j₀ gInf n)
        (tailMetric (I := I) b j₀ gInf n) x =
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
        ((g (j₀ + n)).restrictOpen (I := I) U)
        (gInf n) (gInf n) (inc x) := by
          simpa only [U, V, inc, tailMetric,
            SmoothRiemannianMetric.restrictOpen_flat] using
            DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat (I := I) (tail_ball_le_large b j₀ n)
              ((g (j₀ + n)).restrictOpen (I := I) U) (gInf n) (gInf n) q x
    _ ≤ ε / 2 := hbig

end ApproxData

attribute [local instance] CheegerGromov.Pointed.PointedRiemannianManifold.topology CheegerGromov.Pointed.PointedRiemannianManifold.charted

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [I.Boundaryless] in
theorem chain_ambient_map_inner_bounds
    (j₀ : ℕ) (U : ∀ n, Opens (M (j₀ + n)))
    [∀ n, Nonempty (U n)] [∀ n, SigmaCompactSpace (U n)]
    (S : SmoothSeqSystem I (fun n => U n)) (O₀ : U 0)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hgInf : S.MetricCocycle gInf) (n : ℕ) {ε : ℝ}
    (hbound : ∀ x : U n,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0 ((g (j₀ + n)).restrictOpen (I := I) (U n))
        (gInf n) (gInf n) x ≤ ε) :
    let L := CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf
    let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
    letI : TopologicalSpace L.M := L.topology
    letI : ChartedSpace H L.M := L.charted
    ∀ x ∈ Φ.source n, ∀ v : TangentSpace I x,
      (1 - ε) * L.metric.inner x v v ≤
        (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ∧
      (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
          (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ≤
        (1 + ε) * L.metric.inner x v v := by
  let L := CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf
  let Φ := chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
  let : TopologicalSpace L.M := L.topology
  let : ChartedSpace H L.M := L.charted
  dsimp only
  intro x hx v
  have hz : x ∈ Set.range (S.toSeqSystem.incl n) := hx
  have hpull := S.limitMetric_of_mem gInf hgInf n hz v v
  have hmapv : mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v =
      mfderiv I I (S.inclPartialDiffeo n) x v :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_liftTargetOpen (S.inclPartialDiffeo n) rfl hx v
  have hb := DifferentialGeometry.Geometry.Metric.Convergence.inner_bounds_of_metricTensorErrorNorm_le (I := I)
    ((g (j₀ + n)).restrictOpen (I := I) (U n)) (gInf n)
    (K := Set.univ) (fun y _ => hbound y)
    (Function.invFun (S.toSeqSystem.incl n) x) (Set.mem_univ _)
    (mfderiv I I (S.inclPartialDiffeo n) x v)
  change (1 - ε) * (S.limitMetric gInf hgInf).inner x v v ≤
      (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ∧
    (g (j₀ + n)).inner (Φ.partialDiffeomorph n x)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v)
        (mfderiv I I (Φ.partialDiffeomorph n : L.M → M (j₀ + n)) x v) ≤
      (1 + ε) * (S.limitMetric gInf hgInf).inner x v v
  rw [hpull, hmapv]
  exact hb


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.BallSystem
