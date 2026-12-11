module

public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Topology
public import DifferentialGeometry.Topology.MetricSpace.BallTube

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

@[reducible] noncomputable def inducedEMetricSpace [T3Space M]
    (g : SmoothRiemannianMetric I M) : EMetricSpace M :=
  letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  EMetricSpace.ofRiemannianMetric I M

theorem inducedEMetricSpace_edist [T3Space M] (g : SmoothRiemannianMetric I M) (a b : M) :
    letI := inducedEMetricSpace g
    edist a b = riemannianEDistOf (I := I) g a b :=
  rfl

theorem inducedEMetricSpace_toTopologicalSpace [T3Space M] (g : SmoothRiemannianMetric I M) :
    (inducedEMetricSpace g).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› :=
  rfl

@[reducible] noncomputable def inducedMetricSpace [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) : MetricSpace M :=
  letI := inducedEMetricSpace g
  EMetricSpace.toMetricSpace fun a b => riemannianEDistOf_ne_top (I := I) g a b

theorem inducedMetricSpace_edist [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (a b : M) :
    letI := inducedMetricSpace g
    edist a b = riemannianEDistOf (I := I) g a b :=
  rfl

theorem inducedMetricSpace_dist [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (a b : M) :
    letI := inducedMetricSpace g
    dist a b = (riemannianEDistOf (I := I) g a b).toReal :=
  rfl

theorem inducedMetricSpace_hmetric [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b) := by
  let := inducedMetricSpace g
  intro a b
  exact edist_dist a b

section RiemannianCompleteness

variable [FiniteDimensional ℝ E]

theorem riemannianMetricComplete_iff_inducedEMetricSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M} :
    RiemannianMetricComplete (I := I) g ↔
      letI := inducedEMetricSpace g
      CompleteSpace M :=
  ⟨fun h => h.complete, fun h => ⟨h⟩⟩

theorem riemannianMetricComplete_iff_completeSpace_of_edist
    {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M}
    (hedist : ∀ a b : M, edist a b = riemannianEDistOf (I := I) g a b) :
    RiemannianMetricComplete (I := I) g ↔ CompleteSpace M := by
  have heq : (inducedEMetricSpace g).toPseudoEMetricSpace =
      (‹EMetricSpace M›).toPseudoEMetricSpace := by
    apply PseudoEMetricSpace.ext
    ext a b
    exact (hedist a b).symm
  rw [riemannianMetricComplete_iff_inducedEMetricSpace]
  exact (congrArg (@CompleteSpace M)
    (congrArg (fun m : PseudoEMetricSpace M => m.toUniformSpace) heq)).to_iff

theorem riemannianMetricComplete_iff_completeSpace
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M}
    (hmetric : ∀ a b : M, riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b)) :
    RiemannianMetricComplete (I := I) g ↔ CompleteSpace M :=
  riemannianMetricComplete_iff_completeSpace_of_edist fun a b => by
    rw [hmetric, edist_dist]

theorem riemannianMetricComplete_iff_inducedMetricSpace
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M] {g : SmoothRiemannianMetric I M} :
    RiemannianMetricComplete (I := I) g ↔
      letI := inducedMetricSpace g
      CompleteSpace M :=
  letI := inducedMetricSpace g
  riemannianMetricComplete_iff_completeSpace (inducedMetricSpace_hmetric g)

end RiemannianCompleteness

theorem inducedMetricSpace_toTopologicalSpace [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    (inducedMetricSpace g).toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› :=
  rfl

theorem inducedMetricSpace_toPseudoMetricSpace [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    (inducedMetricSpace g).toPseudoMetricSpace = g.toPseudoMetricSpace :=
  rfl

theorem inducedMetricSpace_ball [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    letI := inducedMetricSpace g
    Metric.ball p r = riemannianBallOf g p r := by
  let := inducedMetricSpace g
  ext y
  rw [Metric.mem_ball, dist_comm, ← edist_lt_ofReal]
  rfl

theorem inducedMetricSpace_closedBall [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r : ℝ} (hr : 0 ≤ r) :
    letI := inducedMetricSpace g
    Metric.closedBall p r = riemannianClosedBallOf g p r := by
  let := inducedMetricSpace g
  ext y
  rw [Metric.mem_closedBall, dist_comm, ← edist_le_ofReal hr]
  rfl

theorem inducedMetricSpace_lipschitzWith_iff [T3Space M] [ConnectedSpace M]
    {g : SmoothRiemannianMetric I M} {ρ : M → ℝ} {Λ : ℝ≥0} :
    letI := inducedMetricSpace g
    LipschitzWith Λ ρ ↔
      ∀ p q : M, |ρ p - ρ q| ≤ Λ * (riemannianEDistOf (I := I) g p q).toReal := by
  let := inducedMetricSpace g
  rw [lipschitzWith_iff_dist_le_mul]
  rfl

theorem inducedMetricSpace_isRiemannianManifold [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I M := by
  let := inducedMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨fun _ _ => rfl⟩

theorem isMetricNorm_of_smoothRiemannianMetric (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g :=
  DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.isMetricNorm_of_riemannianBundle (I := I) g

theorem inducedMetricSpace_riemannian [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I M ∧
      DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g ∧
      IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
  ⟨inducedMetricSpace_isRiemannianManifold g, isMetricNorm_of_smoothRiemannianMetric g,
    Bundle.instIsContinuousRiemannianBundle (g.toContinuousRiemannianMetric)⟩


local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

theorem isRiemannianManifold_of_aligned {Y : Type} [MetricSpace Y] [ChartedSpace E3 Y]
    [IsManifold I3 ∞ Y] (g : SmoothRiemannianMetric I3 Y)
    (hmetric : ∀ a b, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    letI : RiemannianBundle (fun x : Y => TangentSpace I3 x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I3 Y := by
  let instRB_LFR49FIN : RiemannianBundle (fun x : Y => TangentSpace I3 x) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  intro a b
  change edist a b = riemannianEDistOf g a b
  rw [edist_dist, hmetric]

theorem exists_gt_riemannianBallOf_subset_of_riemannianClosedBallOf_subset
    [T3Space M] [CompactSpace M] (g : SmoothRiemannianMetric I M) (p : M) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set M} (hU : IsOpen U) (hsub : riemannianClosedBallOf g p ρ ⊆ U) :
    ∃ r' : ℝ, ρ < r' ∧ riemannianBallOf g p r' ⊆ U :=
  letI : EMetricSpace M := inducedEMetricSpace g
  show ∃ r' : ℝ, ρ < r' ∧ riemannianBallOf g p r' ⊆ U from by
    have hsub' : Metric.closedEBall p (ENNReal.ofReal ρ) ⊆ U := by
      intro x hx
      apply hsub
      rw [Metric.mem_closedEBall] at hx
      rw [edist_comm] at hx
      exact hx
    obtain ⟨r', hr', hball⟩ :=
      DifferentialGeometry.Topology.exists_eball_subset_of_closedEBall_subset p hρ hU hsub'
    refine ⟨r', hr', ?_⟩
    intro x hx
    apply hball
    rw [Metric.mem_eball, edist_comm]
    exact hx

end DifferentialGeometry

end
