module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.DirectedSubsequence.Existence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.CompatibleChainLimits
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.Completeness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.Convergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed


open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable [I.Boundaryless]
variable [NeZero (Module.finrank ℝ E)]

def HasLimitReferenceMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : Convergence.PointedRiemannianConverges (I := I) X L subseq Phi) : Prop :=
  forall k : Nat,
    let D := C.metrics.domain k
    letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Phi k) := D.topology
    letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Phi k) := D.charted
    letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Phi k) := D.smooth
    D.referenceMetric = D.limitMetric

def HasUniformPullbackMetricBounds
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    {Phi : Convergence.PointedRiemannianConvergenceMaps (I := I) X L subseq}
    (C : Convergence.PointedRiemannianConverges (I := I) X L subseq Phi) : Prop :=
  (exists Crel : Real, 1 <= Crel ∧
    forall k : Nat,
      let D := C.metrics.domain k
      letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Phi k) := D.topology
      letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Phi k) := D.charted
      letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Phi k) := D.smooth
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
        (Set.univ : Set (Convergence.MetricSourceDomain (I := I) Phi k))
        D.limitMetric D.pullbackMetric Crel) ∧
  (forall q : Nat, exists Cq : Real, 0 <= Cq ∧
    forall (k : Nat) (x : Convergence.MetricSourceDomain (I := I) Phi k),
      let D := C.metrics.domain k
      letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Phi k) := D.topology
      letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Phi k) := D.charted
      letI : T2Space (Convergence.MetricSourceDomain (I := I) Phi k) := D.t2
      letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Phi k) := D.smooth
      letI : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Phi k) := D.sigmaCompact
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q D.pullbackMetric D.limitMetric x <= Cq)

structure ConvergentMetricChain
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j)) where
  start : ℕ
  one_le_start : 1 ≤ start
  zeroOrderApproximation : ∀ n k, ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
    (Metric.closedBall (b (start + n)) ((2 : ℝ) ^ (start + n))) (1 / 2) 0
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (start + n) k)
    (g (start + n)) (g ((start + n) + k))
  sourceCoverage : ∀ n k,
    (CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n) : Set (M (start + n))) ⊆
      (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (start + n) k).source
  successorCoverage : ∀ n,
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (start + n) 1 :
      M (start + n) → M (start + (n + 1))) ''
        (CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n) : Set (M (start + n))) ⊆
      (CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + (n + 1)) :
        Set (M (start + (n + 1))))
  limitMetric : ∀ n, SmoothRiemannianMetric I
    (CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n))
  derivativesConverge : ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
    ∀ n : ℕ, n₀ ≤ n →
      ∀ l q : ℕ, q ≤ p →
        ∀ x : CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n),
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
            (CheegerGromov.Limit.Metric.BallSystem.chainPullbackSeq (I := I) Ψ g
              (CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n)) (sourceCoverage n) l)
            (limitMetric n) (limitMetric n) x ≤ ε
  successorIsometry : ∀ n,
    let F : CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n) →
        CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + (n + 1)) :=
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.opensMap
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := M) Ψ (start + n) 1)
          (successorCoverage n)
    ∀ (x : CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (start + n))
      (v w : TangentSpace I x),
      (limitMetric n).inner x v w =
        (limitMetric (n + 1)).inner (F x)
          (mfderiv I I F x v) (mfderiv I I F x w)

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem ConvergentMetricChain.tail_metric_derivatives_converge
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (D : ConvergentMetricChain (I := I) b Ψ g) :
    ∀ ε : ℝ, 0 < ε → ∀ p : ℕ, ∃ n₀ : ℕ,
      ∀ n, n₀ ≤ n → ∀ q, q ≤ p → ∀ x : CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
          ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
          (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
          (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x ≤ ε := by
  intro ε hε p
  obtain ⟨n₀, hn₀⟩ := D.derivativesConverge ε hε p
  refine ⟨n₀, fun n hn q hqp x => ?_⟩
  let U := CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (D.start + n)
  let V := CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I V.isOpen)
  let inc : V → U := TopologicalSpace.Opens.inclusion
    (CheegerGromov.Limit.Metric.BallSystem.tail_ball_le_large b D.start n)
  have hbig := hn₀ n hn 0 q hqp (inc x)
  rw [CheegerGromov.Limit.Metric.BallSystem.chain_pullback_zero (I := I) Ψ g U (D.sourceCoverage n)] at hbig
  calc
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) V)
        (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
        (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x =
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) U)
        (D.limitMetric n) (D.limitMetric n) (inc x) := by
          simpa only [U, V, inc, CheegerGromov.Limit.Metric.BallSystem.tailMetric,
            SmoothRiemannianMetric.restrictOpen_flat] using
            DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.metricDerivNorm_flat (I := I) (CheegerGromov.Limit.Metric.BallSystem.tail_ball_le_large b D.start n)
              ((g (D.start + n)).restrictOpen (I := I) U)
              (D.limitMetric n) (D.limitMetric n) q x
    _ ≤ ε := hbig

def tailCollar
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)]
    (b : ∀ j, M j) (j₀ n : ℕ) :
    Set (CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (j₀ + n)) :=
  {x | dist (x : M (j₀ + n)) (b (j₀ + n)) ≤ (2 : ℝ) ^ n}

private theorem tailCollar_compact
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j) (j₀ n : ℕ) (hj₀ : 1 ≤ j₀) :
    IsCompact (tailCollar b j₀ n) := by
  rw [Subtype.isCompact_iff]
  have hpow : (2 : ℝ) ^ n < (2 : ℝ) ^ (j₀ + n) := by
    apply pow_lt_pow_right₀ one_lt_two
    omega
  have hval : Subtype.val '' tailCollar b j₀ n =
      Metric.closedBall (b (j₀ + n)) ((2 : ℝ) ^ n) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [tailCollar, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_comm] using hx
    · intro hy
      have hy' : dist y (b (j₀ + n)) ≤ (2 : ℝ) ^ n := by
        simpa only [Metric.mem_closedBall, dist_comm] using hy
      refine ⟨⟨y, ?_⟩, ?_, rfl⟩
      · change dist y (b (j₀ + n)) < (2 : ℝ) ^ (j₀ + n)
        exact hy'.trans_lt hpow
      · exact hy'
  rw [hval]
  exact isCompact_closedBall _ _

private theorem tailBall_mem
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)]
    (b : ∀ j, M j) (j₀ n : ℕ) (x : CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) :
    TopologicalSpace.Opens.inclusion (CheegerGromov.Limit.Metric.BallSystem.tail_ball_le_large b j₀ n) x ∈
      tailCollar b j₀ n := by
  change dist (x : M (j₀ + n)) (b (j₀ + n)) ≤ (2 : ℝ) ^ n
  exact x.2.le

def HasUniformMetricChainBounds
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (D : ConvergentMetricChain (I := I) b Ψ g) : Prop :=
  (∃ Crel : ℝ, 1 ≤ Crel ∧ ∀ n : ℕ,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
      (Set.univ : Set (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
      (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
      ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n)) Crel) ∧
  (∀ q : ℕ, ∃ Cq : ℝ, 0 ≤ Cq ∧
    ∀ (n : ℕ) (x : CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n),
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
        (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x ≤ Cq)

omit [I.Boundaryless] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem alignedProper
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)} (k : ℕ)
    (P : CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : MetricSpace (X.obj k).M := CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj k) P
    ProperSpace (X.obj k).M := by
  let : TopologicalSpace (X.obj k).M := (X.obj k).topology
  let : MetricSpace (X.obj k).M := CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj k) P
  constructor
  intro x r
  have hcompact :
      @IsCompact (X.obj k).M
        P.ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (letI : MetricSpace (X.obj k).M := P.ms
         Metric.closedBall x r) := by
    let : MetricSpace (X.obj k).M := P.ms
    let : ProperSpace (X.obj k).M := P.proper
    exact isCompact_closedBall x r
  rw [CheegerGromov.Pointed.Metric.ProperMetricOn.top_eq (X.obj k) P] at hcompact
  exact hcompact

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def tailMemberMaps
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (σ : ℕ → ℕ) :
    letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
    letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
    letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
    letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
    letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
    letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
      CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
    letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
      change IsManifold I ∞ (X.obj (σ j)).M
      infer_instance
    letI : ∀ j, Bundle.RiemannianBundle
        (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
      fun j => (X.obj (σ j)).riemBundle
    letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
      refine ⟨fun x y => ?_⟩
      have hreal := (P (σ j)).realizes x y
      rw [edist_dist, ← hreal]
      rfl
    ∀ (Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M
        (X.obj (σ (j + 1))).M (∞ : WithTop ℕ∞))
      (hbase : ∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M)
        (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint)
      (j₀ : ℕ)
      (D₀ : ∀ n k, ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (X.obj (σ (j₀ + n))).basepoint ((2 : ℝ) ^ (j₀ + n)))
        (1 / 2) 0
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun j => (X.obj (σ j)).M) Ψ (j₀ + n) k)
        (X.obj (σ (j₀ + n))).metric (X.obj (σ ((j₀ + n) + k))).metric),
      let b := fun j => (X.obj (σ j)).basepoint
      let g := fun j => (X.obj (σ j)).metric
      letI : ∀ n, Nonempty (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n => CheegerGromov.Limit.Metric.BallSystem.tail_ball_nonempty b j₀ n
      let S := CheegerGromov.Limit.Metric.BallSystem.tailBallSystem (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀
      letI : ∀ n, SigmaCompactSpace (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n =>
        isSigmaCompact_iff_sigmaCompactSpace.mp
          (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n).isOpen)
      ∀ (gTail : ∀ n, SmoothRiemannianMetric I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n))
        (hgTail : S.MetricCocycle gTail),
        Convergence.PointedRiemannianConvergenceMaps (I := I) X
          (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) gTail hgTail)
          (fun n => σ (j₀ + n)) := by
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  intro Ψ hbase j₀ D₀
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  letI : ∀ n, Nonempty (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n => CheegerGromov.Limit.Metric.BallSystem.tail_ball_nonempty b j₀ n
  let S := CheegerGromov.Limit.Metric.BallSystem.tailBallSystem (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (g j) x v)) j₀ D₀
  letI : ∀ n, SigmaCompactSpace (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n).isOpen)
  dsimp only
  intro gTail hgTail
  let Φ : ∀ n, PartialDiffeomorph I I S.toSeqSystem.Lim
      (X.obj (σ (j₀ + n))).M (∞ : WithTop ℕ∞) := fun n =>
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.liftTargetOpen (S.inclPartialDiffeo n) rfl
  refine
    { partialDiffeomorph := Φ
      source_exhausts := ?_
      base_mem := fun n => ?_
      basepoint_map := fun n => ?_ }
  · change DifferentialGeometry.Topology.ExhaustsByOpen (fun k => Set.range (S.toSeqSystem.incl k))
    exact CheegerGromov.Limit.DirectLimit.range_exhausts S
  · change S.toSeqSystem.incl 0 (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) ∈
      Set.range (S.toSeqSystem.incl n)
    exact ⟨S.toSeqSystem.map (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0),
      S.toSeqSystem.incl_comp (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0)⟩
  · calc
      Φ n (S.toSeqSystem.incl 0 (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0)) =
          (S.toSeqSystem.map (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) :
            (X.obj (σ (j₀ + n))).M) :=
        congrArg Subtype.val
          (S.invIncl_incl_le (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0))
      _ = (X.obj (σ (j₀ + n))).basepoint := by
        exact congrArg Subtype.val
          (CheegerGromov.Limit.Metric.BallSystem.tail_ball_system_map_center (I := I) b Ψ hbase g (by
            intro j x v
            with_unfolding_all exact
              (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
                (I := I) (g j) x v)) j₀ D₀ n)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def tailMemberConvergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (σ : ℕ → ℕ) :
    letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
    letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
    letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
    letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
    letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
    letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
      CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
    letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
      change IsManifold I ∞ (X.obj (σ j)).M
      infer_instance
    letI : ∀ j, Bundle.RiemannianBundle
        (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
      fun j => (X.obj (σ j)).riemBundle
    letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
      refine ⟨fun x y => ?_⟩
      have hreal := (P (σ j)).realizes x y
      rw [edist_dist, ← hreal]
      rfl
    ∀ (Ψ : ∀ j, PartialDiffeomorph I I (X.obj (σ j)).M
        (X.obj (σ (j + 1))).M (∞ : WithTop ℕ∞))
      (hbase : ∀ j, (Ψ j : (X.obj (σ j)).M → (X.obj (σ (j + 1))).M)
        (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint)
      (j₀ : ℕ)
      (D₀ : ∀ n k, ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation (I := I)
        (Metric.closedBall (X.obj (σ (j₀ + n))).basepoint ((2 : ℝ) ^ (j₀ + n)))
        (1 / 2) 0
        (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.chainComp (I := I) (Mf := fun j => (X.obj (σ j)).M) Ψ (j₀ + n) k)
        (X.obj (σ (j₀ + n))).metric (X.obj (σ ((j₀ + n) + k))).metric),
      let b := fun j => (X.obj (σ j)).basepoint
      let g := fun j => (X.obj (σ j)).metric
      letI : ∀ n, Nonempty (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n => CheegerGromov.Limit.Metric.BallSystem.tail_ball_nonempty b j₀ n
      let S := CheegerGromov.Limit.Metric.BallSystem.tailBallSystem (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀
      letI : ∀ n, SigmaCompactSpace (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n =>
        isSigmaCompact_iff_sigmaCompactSpace.mp
          (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n).isOpen)
      ∀ (gTail : ∀ n, SmoothRiemannianMetric I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n))
        (hgTail : S.MetricCocycle gTail),
        Convergence.PointedRiemannianConverges (I := I)
            (CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
              (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g)
            (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) gTail hgTail) id
            (CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
              (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail) →
          Convergence.PointedRiemannianConverges (I := I) X
            (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) gTail hgTail)
            (fun n => σ (j₀ + n))
            (tailMemberMaps (I := I) P σ Ψ hbase j₀ D₀ gTail hgTail) := by
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  intro Ψ hbase j₀ D₀
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  letI : ∀ n, Nonempty (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n => CheegerGromov.Limit.Metric.BallSystem.tail_ball_nonempty b j₀ n
  let S := CheegerGromov.Limit.Metric.BallSystem.tailBallSystem (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (g j) x v)) j₀ D₀
  letI : ∀ n, SigmaCompactSpace (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n).isOpen)
  dsimp only
  intro gTail hgTail C
  let XTail := X.subseq (fun n => σ (j₀ + n))
  let bTail : ∀ n, (XTail.obj n).M := fun n =>
    (S.toSeqSystem.map (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) :
      (X.obj (σ (j₀ + n))).M)
  let L := CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) gTail hgTail
  let Φr : Convergence.PointedRiemannianConvergenceMaps (I := I) (XTail.repoint bTail) L id := by
    change Convergence.PointedRiemannianConvergenceMaps (I := I)
      (CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g) L id
    exact CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
      (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail
  have hbase' : ∀ n,
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : TopologicalSpace (XTail.obj (id n)).M := (XTail.obj (id n)).topology
      letI : ChartedSpace H (XTail.obj (id n)).M := (XTail.obj (id n)).charted
      Φr.partialDiffeomorph n L.basepoint = (XTail.obj (id n)).basepoint := by
    intro n
    with_unfolding_all
      change ((Function.invFun (S.toSeqSystem.incl n)
          (S.toSeqSystem.incl 0 (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0)) :
            CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) :
          (X.obj (σ (j₀ + n))).M) =
        (X.obj (σ (j₀ + n))).basepoint
    have hfirst :=
      congrArg Subtype.val
        (S.invIncl_incl_le (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0))
    with_unfolding_all rw [hfirst]
    exact congrArg Subtype.val
      (CheegerGromov.Limit.Metric.BallSystem.tail_ball_system_map_center (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀ n)
  have Cr : Convergence.PointedRiemannianConverges (I := I) (XTail.repoint bTail) L id Φr := by
    change Convergence.PointedRiemannianConverges (I := I)
      (CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g) L id
      (CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail)
    exact C
  have Cu := Cr.unrepoint bTail hbase'
  exact Cu.ofSubseq (fun n => σ (j₀ + n))

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace E] in
theorem chain_limit_metric_eq_pullback
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    (j₀ : ℕ) (U : ∀ n, TopologicalSpace.Opens (M (j₀ + n))) [∀ n, Nonempty (U n)]
    [∀ n, SigmaCompactSpace (U n)]
    (S : SmoothSeqSystem I (fun n => U n)) (O₀ : U 0)
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (gInf : ∀ n, SmoothRiemannianMetric I (U n))
    (hgInf : S.MetricCocycle gInf) (k : ℕ) :
    let Φ := CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
    let D := CanonicalMetricCompactness.canonicalSourceData (I := I) Φ k
    letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Φ k) := D.topology
    letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Φ k) := D.charted
    letI : T2Space (Convergence.MetricSourceDomain (I := I) Φ k) := D.t2
    letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Φ k) := D.smooth
    letI : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Φ k) := D.sigmaCompact
    D.limitMetric = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gInf k)
      (Convergence.metricSourceTargetDiffeomorph (I := I) Φ k) := by
  let Φ := CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ U S O₀ g gInf hgInf
  let D := CanonicalMetricCompactness.canonicalSourceData (I := I) Φ k
  let : TopologicalSpace (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).topology
  let : ChartedSpace H (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M :=
    (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).charted
  let : TopologicalSpace
      ((CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).topology
  let : ChartedSpace H
      ((CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).M :=
    ((CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ U S O₀ g).obj (id k)).charted
  let : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Φ k) := D.topology
  let : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Φ k) := D.charted
  let : T2Space (Convergence.MetricSourceDomain (I := I) Φ k) := D.t2
  let : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Φ k) := D.smooth
  let : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Φ k) := D.sigmaCompact
  let : TopologicalSpace (Convergence.MetricTargetDomain (I := I) Φ k) :=
    Convergence.metricTargetDomainTopology (I := I) Φ k
  let : ChartedSpace H (Convergence.MetricTargetDomain (I := I) Φ k) :=
    Convergence.metricTargetDomainChartedSpace (I := I) Φ k
  let : T2Space (Convergence.MetricTargetDomain (I := I) Φ k) :=
    Convergence.metric_target_domain_t2 (I := I) Φ k
  let : IsManifold I ∞ (Convergence.MetricTargetDomain (I := I) Φ k) :=
    Convergence.metric_target_domain_smooth (I := I) Φ k
  let : SigmaCompactSpace (Convergence.MetricTargetDomain (I := I) Φ k) :=
    Convergence.metric_target_domain_sigma_compact (I := I) Φ k (Convergence.PointedRiemannianConvergenceMaps.isSigmaCompact_target (I := I) Φ k)
  let F := Convergence.metricSourceTargetDiffeomorph (I := I) Φ k
  have metric_ext : ∀ (g₁ g₂ : SmoothRiemannianMetric I
      (Convergence.MetricSourceDomain (I := I) Φ k)),
      (∀ (x : Convergence.MetricSourceDomain (I := I) Φ k) (v w : TangentSpace I x),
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
  let z : (CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S O₀ gInf hgInf).M := x
  with_unfolding_all
    change (S.limitMetric gInf hgInf).inner
      z v w =
    (gInf k).inner (F x : U k)
      (mfderiv I I F x v) (mfderiv I I F x w)
  have hz : z ∈ Set.range (S.toSeqSystem.incl k) := x.2
  rw [S.limitMetric_of_mem gInf hgInf k hz v w]
  with_unfolding_all
    change (gInf k).inner (Function.invFun (S.toSeqSystem.incl k) z)
        (mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z v)
        (mfderiv I I (Function.invFun (S.toSeqSystem.incl k)) z w) =
      (gInf k).inner
        (Convergence.metricSourceTargetDiffeomorph (I := I) Φ k x : U k)
        (mfderiv I I (Convergence.metricSourceTargetDiffeomorph (I := I) Φ k) x v)
        (mfderiv I I (Convergence.metricSourceTargetDiffeomorph (I := I) Φ k) x w)
  have hFv :
      mfderiv I I (Convergence.metricSourceTargetDiffeomorph (I := I) Φ k) x v =
        mfderiv I I (Φ.map k) z v := by
    exact Convergence.metric_source_target_diffeomorph_mfderiv (I := I) Φ k x v
  have hFw :
      mfderiv I I (Convergence.metricSourceTargetDiffeomorph (I := I) Φ k) x w =
        mfderiv I I (Φ.map k) z w := by
    exact Convergence.metric_source_target_diffeomorph_mfderiv (I := I) Φ k x w
  rw [hFv, hFw]
  have hxSource : z ∈ (S.inclPartialDiffeo k).source := by
    change z ∈ Set.range (S.toSeqSystem.incl k)
    exact x.2
  have hFx : (F x : U k) = Function.invFun (S.toSeqSystem.incl k) z := by
    apply Subtype.ext
    have hmapPoint : Φ.map k z =
        ((Function.invFun (S.toSeqSystem.incl k) z : U k) : M (j₀ + k)) := rfl
    exact (Convergence.metric_source_target_diffeomorph_apply (I := I) Φ k x).trans hmapPoint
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covFlat_eq
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    [SigmaCompactSpace U] [T2Space U] [T2Space V]
    (h gRef : SmoothRiemannianMetric I U) (a : ℕ) (x : V) :
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
        (h.restrictOpenOfSubset (I := I) hVU)
        (gRef.restrictOpenOfSubset (I := I) hVU) x =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a h gRef
        (TopologicalSpace.Opens.inclusion hVU x) := by
  let W := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.nestedOpen (M := M) (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I W.isOpen)
  let : IsManifold I 1 V := IsManifold.of_le (I := I) (M := V) (n := ∞) (by decide)
  let : IsManifold I 2 V := IsManifold.of_le (I := I) (M := V) (n := ∞) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) V := by
    change IsManifold I ∞ V
    infer_instance
  let : IsManifold I 1 W := IsManifold.of_le (I := I) (M := W) (n := ∞) (by decide)
  let : IsManifold I 2 W := IsManifold.of_le (I := I) (M := W) (n := ∞) (by decide)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) W := by
    change IsManifold I ∞ W
    infer_instance
  let F := DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.flatNestedDiffeo (H := H) (I := I) (M := M) hVU
  rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.restrictSubset_pull (I := I) hVU h, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat.restrictSubset_pull (I := I) hVU gRef]
  calc
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (h.restrictOpen (I := I) W) F)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gRef.restrictOpen (I := I) W) F) x =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a
        (h.restrictOpen (I := I) W) (gRef.restrictOpen (I := I) W) (F x) :=
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_pullback (I := I) a
        (h.restrictOpen (I := I) W) (gRef.restrictOpen (I := I) W) F x
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a h gRef ((F x : W) : U) :=
      DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen (I := I) h gRef W a (F x)
    _ = DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a h gRef
        (TopologicalSpace.Opens.inclusion hVU x) := by rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem ConvergentMetricChain.uniform_metric_bounds
    {M : ℕ → Type u} [∀ j, MetricSpace (M j)] [∀ j, ChartedSpace H (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, SigmaCompactSpace (M j)] [∀ j, T2Space (M j)]
    [∀ j, ProperSpace (M j)]
    (b : ∀ j, M j)
    (Ψ : ∀ j, PartialDiffeomorph I I (M j) (M (j + 1)) (∞ : WithTop ℕ∞))
    (g : ∀ j, SmoothRiemannianMetric I (M j))
    (D : ConvergentMetricChain (I := I) b Ψ g) :
    HasUniformMetricChainBounds (I := I) b Ψ g D := by
  classical
  constructor
  · set dim : ℝ := (Module.finrank ℝ E : ℝ) with hdim
    have hdim0 : 0 ≤ dim := by rw [hdim]; positivity
    set ε₀ : ℝ := 1 / (2 * dim + 2) with hε₀
    have hε₀pos : 0 < ε₀ := by rw [hε₀]; positivity
    obtain ⟨n₀, hn₀⟩ := D.tail_metric_derivatives_converge b Ψ g ε₀ hε₀pos 0
    have htail : ∀ n, n₀ ≤ n →
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
          (Set.univ : Set (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
          (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
          ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n)) 2 := by
      intro n hn
      have htwo : (2 : ℝ) = (1 - (1 / 2 : ℝ))⁻¹ := by norm_num
      rw [htwo]
      refine DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOn_of_metricDerivNorm
        ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
        (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) (by norm_num) (by norm_num) ?_
      intro x _
      have hfr : (Module.finrank ℝ (TangentSpace I x) : ℝ) = dim := by
        rw [hdim]
        rfl
      rw [hfr]
      have hmd := hn₀ n hn 0 (le_refl 0) x
      calc
        dim * DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) 0
            ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
            (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
            (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x ≤ dim * ε₀ :=
          mul_le_mul_of_nonneg_left hmd hdim0
        _ ≤ 1 / 2 := by
          rw [hε₀, mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
    have hhead : ∀ n : ℕ, ∃ Cn : ℝ,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I)
          (Set.univ : Set (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
          (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
          ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n)) Cn := by
      intro n
      let U := CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (D.start + n)
      let V := CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
      let inc : V → U := TopologicalSpace.Opens.inclusion
        (CheegerGromov.Limit.Metric.BallSystem.tail_ball_le_large b D.start n)
      obtain ⟨Cn, hCn⟩ := DifferentialGeometry.Geometry.Metric.Convergence.equivOn_compact (I := I)
        (tailCollar_compact b D.start n D.one_le_start)
        (D.limitMetric n) ((g (D.start + n)).restrictOpen (I := I) U)
      refine ⟨Cn, hCn.1, fun x _ v => ?_⟩
      have hx := hCn.2 (inc x) (tailBall_mem b D.start n x) v
      with_unfolding_all exact hx
    choose Chead hChead using hhead
    have hChead0 : ∀ n, 0 ≤ Chead n := fun n =>
      le_trans zero_le_one (hChead n).1
    let Crel : ℝ := 2 + ∑ n ∈ Finset.range n₀, Chead n
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₀, Chead n :=
      Finset.sum_nonneg fun n _ => hChead0 n
    refine ⟨Crel, by dsimp only [Crel]; linarith, fun n => ?_⟩
    by_cases hn : n₀ ≤ n
    · exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (htail n hn) (by
        dsimp only [Crel]
        linarith)
    · have hnlt : n < n₀ := Nat.lt_of_not_le hn
      refine DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (hChead n) ?_
      have hsingle : Chead n ≤ ∑ j ∈ Finset.range n₀, Chead j :=
        Finset.single_le_sum (fun j _ => hChead0 j) (Finset.mem_range.mpr hnlt)
      dsimp only [Crel]
      linarith
  · intro q
    obtain ⟨n₀, hn₀⟩ := D.tail_metric_derivatives_converge b Ψ g 1 one_pos q
    set dim : ℝ := (Module.finrank ℝ E : ℝ) with hdim
    let Ctail : ℝ := Real.sqrt dim + 1
    have hsqrt0 : 0 ≤ Real.sqrt dim := Real.sqrt_nonneg _
    have hCtail0 : 0 ≤ Ctail := by
      dsimp only [Ctail]
      positivity
    have htail : ∀ n, n₀ ≤ n → ∀ x : CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
          ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
          (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x ≤ Ctail := by
      intro n hn x
      have hdiff := hn₀ n hn q (le_refl q) x
      refine (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_le_add (I := I) q
        ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
        (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
        (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x).trans ?_
      cases q with
      | zero =>
          have hself := DifferentialGeometry.Geometry.Metric.Convergence.covNorm0_le (I := I)
            (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n)
            (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x
            (C := 1) (le_refl 1) (by
              intro v
              simp only [inv_one, one_mul]
              exact ⟨le_rfl, le_rfl⟩)
          rw [← hdim] at hself
          dsimp only [Ctail]
          linarith
      | succ a =>
          rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covNorm_self_succ (I := I)]
          dsimp only [Ctail]
          linarith
    have hhead : ∀ n : ℕ, ∃ Cn : ℝ, 0 ≤ Cn ∧
        ∀ x : CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n,
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            ((g (D.start + n)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n))
            (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x ≤ Cn := by
      intro n
      let U := CheegerGromov.Limit.Metric.BallSystem.ballOpen b (fun s => (2 : ℝ) ^ s) (D.start + n)
      let V := CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b D.start n
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
      let inc : V → U := TopologicalSpace.Opens.inclusion
        (CheegerGromov.Limit.Metric.BallSystem.tail_ball_le_large b D.start n)
      obtain ⟨Cn, hCn⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I)
        (tailCollar_compact b D.start n D.one_le_start) q
        ((g (D.start + n)).restrictOpen (I := I) U) (D.limitMetric n)
      refine ⟨max 0 Cn, le_max_left _ _, fun x => ?_⟩
      have hflat := covFlat_eq (I := I) (CheegerGromov.Limit.Metric.BallSystem.tail_ball_le_large b D.start n)
        ((g (D.start + n)).restrictOpen (I := I) U) (D.limitMetric n) q x
      have heq :
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
              ((g (D.start + n)).restrictOpen (I := I) V)
              (CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b D.start D.limitMetric n) x =
            DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
              ((g (D.start + n)).restrictOpen (I := I) U) (D.limitMetric n) (inc x) := by
        simpa only [U, V, inc, CheegerGromov.Limit.Metric.BallSystem.tailMetric,
          SmoothRiemannianMetric.restrictOpen_flat] using hflat
      rw [heq]
      exact (hCn (inc x) (tailBall_mem b D.start n x)).trans (le_max_right _ _)
    choose Chead hChead0 hChead using hhead
    let Cq : ℝ := Ctail + ∑ n ∈ Finset.range n₀, Chead n
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range n₀, Chead n :=
      Finset.sum_nonneg fun n hn => hChead0 n
    refine ⟨Cq, by dsimp only [Cq]; linarith, fun n x => ?_⟩
    by_cases hn : n₀ ≤ n
    · exact (htail n hn x).trans (by
        dsimp only [Cq]
        linarith)
    · have hnlt : n < n₀ := Nat.lt_of_not_le hn
      have hsingle : Chead n ≤ ∑ j ∈ Finset.range n₀, Chead j :=
        Finset.single_le_sum (fun j _ => hChead0 j) (Finset.mem_range.mpr hnlt)
      exact (hChead n x).trans (by
        dsimp only [Cq]
        linarith)

namespace CanonicalMetricCompactness

def ofSubsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (f : Nat -> Nat) (hf : StrictMono f)
    (D : CanonicalMetricCompactness (I := I) (X.subseq f)) :
    CanonicalMetricCompactness (I := I) X where
  compactness := D.compactness.ofSeqSubseq f hf
  domain_eq_canonical := by
    intro k
    change Convergence.MetricSourceData.ofSeqSubseq (I := I) f k
        (D.compactness.convergence.metrics.domain k) =
      canonicalSourceData (I := I) (D.compactness.maps.ofSeqSubseq f) k
    rw [D.domain_eq_canonical k]
    rfl
  reference_eq_limit := by
    intro k
    with_unfolding_all exact D.reference_eq_limit k
  uniformly_equivalent := by
    obtain ⟨Crel, hCrel, hrel⟩ := D.uniformly_equivalent
    refine ⟨Crel, hCrel, fun k => ?_⟩
    with_unfolding_all exact hrel k
  covariant_derivatives_bounded := by
    intro q
    obtain ⟨Cq, hCq, hcov⟩ := D.covariant_derivatives_bounded q
    refine ⟨Cq, hCq, fun k x => ?_⟩
    with_unfolding_all exact hcov k x

end CanonicalMetricCompactness

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
noncomputable def connectedCanonicalMetricCompactnessOfConvergentChain
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (Ψ : letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
         letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
         letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
         ∀ j, PartialDiffeomorph I I ((X.obj (σ j)).M) ((X.obj (σ (j + 1))).M)
           (∞ : WithTop ℕ∞))
    (hbase : ∀ j, Ψ j (X.obj (σ j)).basepoint = (X.obj (σ (j + 1))).basepoint)
    (D : letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
         letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
         letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
         letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
         letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
         letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
         ConvergentMetricChain (I := I) (fun j => (X.obj (σ j)).basepoint) Ψ
           (fun j => (X.obj (σ j)).metric)) :
    ConnectedCanonicalMetricCompactness (I := I) X := by
  classical
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  letI : ∀ j, ProperSpace (X.obj (σ j)).M := fun j =>
    alignedProper (I := I) (σ j) (P (σ j))
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  let j₀ := D.start
  have hj₀ : 1 ≤ j₀ := D.one_le_start
  let D₀ := D.zeroOrderApproximation
  let hU := D.sourceCoverage
  let hmap := D.successorCoverage
  let gInf := D.limitMetric
  have hclose := D.derivativesConverge
  have hstep := D.successorIsometry
  letI : ∀ n, Nonempty (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n => CheegerGromov.Limit.Metric.BallSystem.tail_ball_nonempty b j₀ n
  letI : ∀ n, SigmaCompactSpace (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n =>
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n).isOpen)
  let S := CheegerGromov.Limit.Metric.BallSystem.tailBallSystem (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
        (I := I) (g j) x v)) j₀ D₀
  let gTail := CheegerGromov.Limit.Metric.BallSystem.tailMetric (I := I) b j₀ gInf
  let hgTail : S.MetricCocycle gTail :=
    CheegerGromov.Limit.Metric.BallSystem.tail_ball_system_metric_cocycle (I := I) b Ψ hbase g (by
      intro j x v
      with_unfolding_all exact
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (g j) x v)) j₀ D₀ hU hmap gInf hstep
  let L := CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle S (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) gTail hgTail
  let maps := tailMemberMaps (I := I) P σ Ψ hbase j₀ D₀ gTail hgTail
  have hcomplete : MetricComplete (I := I) L := by
    exact CheegerGromov.Limit.Metric.tail_limit_complete (I := I) b Ψ hbase g (by
      intro j x v
      with_unfolding_all exact
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
          (I := I) (g j) x v)) j₀ hj₀ D₀
      hU hmap gInf hstep hclose
  let hchain := CheegerGromov.Limit.Metric.tailAmbientPointedRiemannianConvergence (I := I) b Ψ hbase g (by
    intro j x v
    with_unfolding_all exact
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
      (I := I) (g j) x v)) j₀ D₀
    hU hmap gInf hstep hclose
  have hchain_ref : HasLimitReferenceMetric (I := I) hchain := by
    intro k
    simp only [hchain, CheegerGromov.Limit.Metric.tailAmbientPointedRiemannianConvergence,
      CheegerGromov.Limit.Metric.ambientPointedRiemannianConvergence,
      Convergence.PointedRiemannianConverges.ofRestrictPullback,
      Convergence.MetricConvergenceData.ofRestrictPullback,
      Convergence.MetricConvergenceData.ofDerivNormSupOn,
      Convergence.MetricSourceData.ofRestrictPullback, Convergence.MetricSourceData.ofCanonical,
      CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle, CheegerGromov.Limit.DirectLimit.pointedDirectLimit]
    with_unfolding_all rfl
  have hchain_domain : forall k : Nat,
      hchain.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I)
          (CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
            (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail) k := by
    intro k
    simp only [hchain, CheegerGromov.Limit.Metric.tailAmbientPointedRiemannianConvergence,
      CheegerGromov.Limit.Metric.ambientPointedRiemannianConvergence,
      Convergence.PointedRiemannianConverges.ofRestrictPullback,
      Convergence.MetricConvergenceData.ofRestrictPullback,
      Convergence.MetricConvergenceData.ofDerivNormSupOn,
      CanonicalMetricCompactness.canonicalSourceData, CanonicalMetricCompactness.canonicalReferenceMetric,
      CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle, CheegerGromov.Limit.DirectLimit.pointedDirectLimit]
    rfl
  have hstage : HasUniformMetricChainBounds (I := I) b Ψ g D :=
    D.uniform_metric_bounds (I := I) b Ψ g
  have hchain_bounds : HasUniformPullbackMetricBounds (I := I) hchain := by
    constructor
    · obtain ⟨Crel, hCrel, hrel⟩ := hstage.1
      refine ⟨Crel, hCrel, fun k => ?_⟩
      simp only [hchain, CheegerGromov.Limit.Metric.tailAmbientPointedRiemannianConvergence,
        CheegerGromov.Limit.Metric.ambientPointedRiemannianConvergence,
        Convergence.PointedRiemannianConverges.ofRestrictPullback,
        Convergence.MetricConvergenceData.ofRestrictPullback,
        Convergence.MetricConvergenceData.ofDerivNormSupOn,
        CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle, CheegerGromov.Limit.DirectLimit.pointedDirectLimit]
      let Φc := CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail
      let Dc := CanonicalMetricCompactness.canonicalSourceData (I := I) Φc k
      let : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.topology
      let : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.charted
      let : T2Space (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.t2
      let : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.smooth
      let : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.sigmaCompact
      let : TopologicalSpace (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metricTargetDomainTopology (I := I) Φc k
      let : ChartedSpace H (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metricTargetDomainChartedSpace (I := I) Φc k
      let : T2Space (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metric_target_domain_t2 (I := I) Φc k
      let : IsManifold I ∞ (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metric_target_domain_smooth (I := I) Φc k
      let : SigmaCompactSpace (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metric_target_domain_sigma_compact (I := I) Φc k
          (Convergence.PointedRiemannianConvergenceMaps.isSigmaCompact_target (I := I) Φc k)
      let F := Convergence.metricSourceTargetDiffeomorph (I := I) Φc k
      change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ
        Dc.limitMetric Dc.pullbackMetric Crel
      rw [chain_limit_metric_eq_pullback (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail k]
      change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) Set.univ
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gTail k) F)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
          ((g (j₀ + k)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k)) F) Crel
      exact DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOn_pullback (I := I)
        (Set.univ : Set (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k)) (gTail k)
        ((g (j₀ + k)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k))
        Crel (hrel k) F (by simp)
    · intro q
      obtain ⟨Cq, hCq, hcov⟩ := hstage.2 q
      refine ⟨Cq, hCq, fun k x => ?_⟩
      simp only [hchain, CheegerGromov.Limit.Metric.tailAmbientPointedRiemannianConvergence,
        CheegerGromov.Limit.Metric.ambientPointedRiemannianConvergence,
        Convergence.PointedRiemannianConverges.ofRestrictPullback,
        Convergence.MetricConvergenceData.ofRestrictPullback,
        Convergence.MetricConvergenceData.ofDerivNormSupOn,
        CheegerGromov.Limit.DirectLimit.pointedDirectLimitOfMetricCocycle, CheegerGromov.Limit.DirectLimit.pointedDirectLimit]
      let Φc := CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail
      let Dc := CanonicalMetricCompactness.canonicalSourceData (I := I) Φc k
      let : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.topology
      let : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.charted
      let : T2Space (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.t2
      let : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.smooth
      let : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Φc k) := Dc.sigmaCompact
      let : TopologicalSpace (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metricTargetDomainTopology (I := I) Φc k
      let : ChartedSpace H (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metricTargetDomainChartedSpace (I := I) Φc k
      let : T2Space (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metric_target_domain_t2 (I := I) Φc k
      let : IsManifold I ∞ (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metric_target_domain_smooth (I := I) Φc k
      let : SigmaCompactSpace (Convergence.MetricTargetDomain (I := I) Φc k) :=
        Convergence.metric_target_domain_sigma_compact (I := I) Φc k
          (Convergence.PointedRiemannianConvergenceMaps.isSigmaCompact_target (I := I) Φc k)
      let F := Convergence.metricSourceTargetDiffeomorph (I := I) Φc k
      change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        Dc.pullbackMetric Dc.limitMetric x ≤ Cq
      rw [chain_limit_metric_eq_pullback (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail k]
      change DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
          ((g (j₀ + k)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k)) F)
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gTail k) F) x ≤ Cq
      have hpull :
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I)
              ((g (j₀ + k)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k)) F)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (I := I) (gTail k) F) x =
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q
            ((g (j₀ + k)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k))
            (gTail k) (F x) := by
        let : TopologicalSpace (Convergence.MetricSourceDomain (I := I) Φc k) :=
          Convergence.metricSourceDomainTopology (I := I) Φc k
        let : ChartedSpace H (Convergence.MetricSourceDomain (I := I) Φc k) :=
          Convergence.metricSourceDomainChartedSpace (I := I) Φc k
        let : T2Space (Convergence.MetricSourceDomain (I := I) Φc k) :=
          Convergence.metric_source_domain_t2 (I := I) Φc k
        let : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) Φc k) :=
          Convergence.metric_source_domain_smooth (I := I) Φc k
        let : SigmaCompactSpace (Convergence.MetricSourceDomain (I := I) Φc k) :=
          Convergence.metric_source_domain_sigma_compact (I := I) Φc k
            (Convergence.PointedRiemannianConvergenceMaps.isSigmaCompact_source
              (I := I) Φc k)
        with_unfolding_all
          convert DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_pullback (I := I) q
            ((g (j₀ + k)).restrictOpen (I := I) (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ k))
            (gTail k) F x using 1
      rw [hpull]
      exact hcov k (F x)
  let XTail := X.subseq (fun n => σ (j₀ + n))
  let bTail : forall n, (XTail.obj n).M := fun n =>
    (S.toSeqSystem.map (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) :
      (X.obj (σ (j₀ + n))).M)
  let Φr : Convergence.PointedRiemannianConvergenceMaps (I := I) (XTail.repoint bTail) L id := by
    change Convergence.PointedRiemannianConvergenceMaps (I := I)
      (CheegerGromov.Limit.Metric.BallSystem.chainAmbientSeq (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
        (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g) L id
    exact CheegerGromov.Limit.Metric.BallSystem.chainAmbientMaps (I := I) j₀ (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀) S
      (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0) g gTail hgTail
  have hbase' : forall n,
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : TopologicalSpace (XTail.obj (id n)).M := (XTail.obj (id n)).topology
      letI : ChartedSpace H (XTail.obj (id n)).M := (XTail.obj (id n)).charted
      Φr.partialDiffeomorph n L.basepoint = (XTail.obj (id n)).basepoint := by
    intro n
    with_unfolding_all
      change ((Function.invFun (S.toSeqSystem.incl n)
          (S.toSeqSystem.incl 0 (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0)) :
            CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) :
          (X.obj (σ (j₀ + n))).M) =
        (X.obj (σ (j₀ + n))).basepoint
    have hfirst :=
      congrArg Subtype.val
        (S.invIncl_incl_le (Nat.zero_le n) (CheegerGromov.Limit.Metric.BallSystem.tailCenter b j₀ 0))
    with_unfolding_all rw [hfirst]
    exact congrArg Subtype.val
      (CheegerGromov.Limit.Metric.BallSystem.tail_ball_system_map_center (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ D₀ n)
  let hconverges : Convergence.PointedRiemannianConverges (I := I) X L
      (fun n => σ (j₀ + n)) maps :=
    tailMemberConvergence (I := I) P σ Ψ hbase j₀ D₀ gTail hgTail hchain
  have hconverges_ref : HasLimitReferenceMetric (I := I) hconverges := by
    intro k
    with_unfolding_all exact hchain_ref k
  have hconverges_domain : forall k : Nat,
      hconverges.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) maps k := by
    intro k
    change Convergence.MetricSourceData.ofSubseq (I := I) (fun n => σ (j₀ + n)) k
        (Convergence.MetricSourceData.unrepoint (I := I) bTail hbase' k
          (hchain.metrics.domain k)) =
      CanonicalMetricCompactness.canonicalSourceData (I := I) maps k
    rw [hchain_domain k]
    rfl
  let mc : Convergence.MetricCompactLimit (I := I) X :=
    { subseq := fun n => σ (j₀ + n)
      strictMono := fun _ _ hnm => hσ (Nat.add_lt_add_left hnm j₀)
      limit := L
      limit_complete := hcomplete
      maps := maps
      convergence := hconverges }
  have hbounds : HasUniformPullbackMetricBounds (I := I) hconverges := by
    with_unfolding_all exact hchain_bounds
  let C : CanonicalMetricCompactness (I := I) X :=
    { compactness := mc
      domain_eq_canonical := by
        intro k
        exact hconverges_domain k
      reference_eq_limit := by
        intro k
        exact hconverges_ref k
      uniformly_equivalent := by
        simpa only [mc] using hbounds.1
      covariant_derivatives_bounded := by
        simpa only [mc] using hbounds.2 }
  have hsource : ∀ n, IsCompact (closure (Set.range (S.toSeqSystem.incl n))) ∧
      closure (Set.range (S.toSeqSystem.incl n)) ⊆
        Set.range (S.toSeqSystem.incl (n + 1)) := by
    intro n
    obtain ⟨K, hK, hmap⟩ := CheegerGromov.Limit.Metric.BallSystem.tail_ball_system_step_range_compact
      (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) j₀ hj₀ D₀ n
    have hcompactImage : IsCompact
        (S.toSeqSystem.incl (n + 1) '' K) :=
      hK.image (S.toSeqSystem.continuous_incl (n + 1))
    have hclosedImage : IsClosed (S.toSeqSystem.incl (n + 1) '' K) :=
      hcompactImage.isClosed
    have hsource : Set.range (S.toSeqSystem.incl n) ⊆
        S.toSeqSystem.incl (n + 1) '' K := by
      rintro z ⟨x, rfl⟩
      rw [← S.toSeqSystem.incl_comp (Nat.le_succ n) x]
      exact ⟨S.toSeqSystem.map (Nat.le_succ n) x,
        hmap ⟨x, rfl⟩, rfl⟩
    have hclosure : closure (Set.range (S.toSeqSystem.incl n)) ⊆
        S.toSeqSystem.incl (n + 1) '' K :=
      closure_minimal hsource hclosedImage
    have hcompact : IsCompact (closure (Set.range (S.toSeqSystem.incl n))) :=
      hcompactImage.of_isClosed_subset isClosed_closure hclosure
    have hnext : closure (Set.range (S.toSeqSystem.incl n)) ⊆
        Set.range (S.toSeqSystem.incl (n + 1)) := by
      intro z hz
      obtain ⟨y, _hyK, rfl⟩ := hclosure hz
      exact ⟨y, rfl⟩
    exact ⟨hcompact, hnext⟩
  let : ∀ n, PreconnectedSpace (CheegerGromov.Limit.Metric.BallSystem.tailBallOpen b j₀ n) := fun n =>
    CheegerGromov.Limit.Metric.BallSystem.tail_ball_preconnected (I := I) b j₀ n
  refine
    { canonical := C
      connected := ?_
      source_precompact := ?_
      source_connected := ?_
      source_closure_subset := ?_ }
  · change ConnectedSpace S.toSeqSystem.Lim
    infer_instance
  · intro n
    change IsCompact (closure (Set.range (S.toSeqSystem.incl n)))
    exact (hsource n).1
  · intro n
    change IsConnected (Set.range (S.toSeqSystem.incl n))
    exact ⟨Set.range_nonempty _, isPreconnected_range (S.toSeqSystem.continuous_incl n)⟩
  · intro n
    change closure (Set.range (S.toSeqSystem.incl n)) ⊆
      Set.range (S.toSeqSystem.incl (n + 1))
    exact (hsource n).2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
opaque connectedCanonicalMetricCompactness
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    ConnectedCanonicalMetricCompactness (I := I) X := by
  classical
  let hdirectedEx := ApproximateIsometry.DirectedSubsequence.exists_directed_approximate_isometry_subsequence (I := I) P B
  let σ := Classical.choose hdirectedEx
  have hσpack := Classical.choose_spec hdirectedEx
  have hσ : StrictMono σ := hσpack.1
  have hdirected := hσpack.2
  letI : ∀ j, TopologicalSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).topology
  letI : ∀ j, ChartedSpace H (X.obj (σ j)).M := fun j => (X.obj (σ j)).charted
  letI : ∀ j, IsManifold I ∞ (X.obj (σ j)).M := fun j => (X.obj (σ j)).smooth
  letI : ∀ j, T2Space (X.obj (σ j)).M := fun j => (X.obj (σ j)).t2
  letI : ∀ j, SigmaCompactSpace (X.obj (σ j)).M := fun j => (X.obj (σ j)).sigmaCompact
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j => (P (σ j)).ms
  let Ψ := Classical.choose hdirected
  have hΨpack := Classical.choose_spec hdirected
  have hbase := hΨpack.1
  have hdata := hΨpack.2
  letI : ∀ j, MetricSpace (X.obj (σ j)).M := fun j =>
    CheegerGromov.Pointed.Metric.ProperMetricOn.alignedMetricSpace (X.obj (σ j)) (P (σ j))
  letI : ∀ j, IsManifold I ((∞ : WithTop ℕ∞) + 1) (X.obj (σ j)).M := fun j => by
    change IsManifold I ∞ (X.obj (σ j)).M
    infer_instance
  letI : ∀ j, Bundle.RiemannianBundle
      (fun x : (X.obj (σ j)).M => TangentSpace I x) :=
    fun j => (X.obj (σ j)).riemBundle
  letI : ∀ j, IsRiemannianManifold I (X.obj (σ j)).M := fun j => by
    refine ⟨fun x y => ?_⟩
    have hreal := (P (σ j)).realizes x y
    rw [edist_dist, ← hreal]
    rfl
  letI : ∀ j, ProperSpace (X.obj (σ j)).M := fun j =>
    alignedProper (I := I) (σ j) (P (σ j))
  let b := fun j => (X.obj (σ j)).basepoint
  let g := fun j => (X.obj (σ j)).metric
  have hD : Nonempty (ConvergentMetricChain (I := I) b Ψ g) := by
    obtain ⟨j₀, hj₀, D₀, hU, hmap, _φ, _hφ, gInf, _hconv, hclose, hstep⟩ :=
      CheegerGromov.Limit.Metric.exists_compatible_chain_pullback_metric_limits (I := I) b Ψ hbase g (by
        intro j x v
        with_unfolding_all exact
          (DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm
            (I := I) (g j) x v)) hdata
    exact ⟨
      { start := j₀
        one_le_start := hj₀
        zeroOrderApproximation := D₀
        sourceCoverage := hU
        successorCoverage := hmap
        limitMetric := gInf
        derivativesConverge := hclose
        successorIsometry := hstep }⟩
  let D := Classical.choice hD
  exact connectedCanonicalMetricCompactnessOfConvergentChain (I := I) P σ hσ Ψ hbase D

noncomputable def canonicalMetricCompactness
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    CanonicalMetricCompactness (I := I) X :=
  (connectedCanonicalMetricCompactness (I := I) P B).canonical

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_connected
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ConnectedSpace C.compactness.limit.M := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).connected

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_source_precompact
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ∀ n, IsCompact (closure (C.compactness.maps.source n)) := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).source_precompact

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_source_connected
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ∀ n, IsConnected (C.compactness.maps.source n) := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).source_connected

omit [NeZero (Module.finrank ℝ E)] in
theorem canonical_metric_compactness_source_closure_subset
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    let C := canonicalMetricCompactness (I := I) P B
    letI : TopologicalSpace C.compactness.limit.M := C.compactness.limit.topology
    ∀ n, closure (C.compactness.maps.source n) ⊆
      C.compactness.maps.source (n + 1) := by
  with_unfolding_all exact
    (connectedCanonicalMetricCompactness (I := I) P B).source_closure_subset

noncomputable def metricCompactnessOfPairwiseApproximateIsometries
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (B : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (X := X) P) :
    Convergence.MetricCompactLimit (I := I) X :=
  (canonicalMetricCompactness (I := I) P B).compactness

def HasSubsequencePairwiseApproximateIsometries
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (P : ∀ k, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) : Prop :=
  ∃ σ : Nat → Nat, StrictMono σ ∧
    ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (I := I) (X := X.subseq σ) (fun k => P (σ k))

theorem exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : Nat,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hsub : HasSubsequencePairwiseApproximateIsometries (I := I) X
      (fun k => CheegerGromov.Pointed.Metric.properMetricOn (I := I) (X.obj k)
        (hcomplete.complete k) (hconnected k))) :
    Nonempty (ConnectedCanonicalMetricCompactness (I := I) X) := by
  obtain ⟨σ, hσ, hpair⟩ := hsub
  let Pσ : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) ((X.subseq σ).obj k) :=
    fun k => CheegerGromov.Pointed.Metric.properMetricOn (I := I) ((X.subseq σ).obj k)
      ((hcomplete.subseq σ).complete k)
      (PointedRiemannianSeq.connected_subseq hconnected σ k)
  have hpair' : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (I := I) (X := X.subseq σ) Pσ := hpair
  let Cσ : CanonicalMetricCompactness (I := I) (X.subseq σ) :=
    canonicalMetricCompactness (I := I) Pσ hpair'
  have hconnσ := canonical_metric_compactness_connected (I := I) Pσ hpair'
  let C : CanonicalMetricCompactness (I := I) X := Cσ.ofSubsequence σ hσ
  refine ⟨
    { canonical := C
      connected := ?_
      source_precompact := ?_
      source_connected := ?_
      source_closure_subset := ?_ }⟩
  · have hlim : C.compactness.limit = Cσ.compactness.limit := rfl
    rw [hlim]
    exact hconnσ
  · with_unfolding_all exact
      canonical_metric_compactness_source_precompact (I := I) Pσ hpair'
  · with_unfolding_all exact
      canonical_metric_compactness_source_connected (I := I) Pσ hpair'
  · with_unfolding_all exact
      canonical_metric_compactness_source_closure_subset (I := I) Pσ hpair'


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
