import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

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

theorem inducedEMetricSpace_completeSpace [T3Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedEMetricSpace g
    CompleteSpace M := by
  let := inducedEMetricSpace g
  exact complete_of_compact

theorem inducedMetricSpace_completeSpace [T3Space M] [ConnectedSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    CompleteSpace M := by
  let := inducedMetricSpace g
  exact complete_of_compact

theorem inducedMetricSpace_properSpace [T3Space M] [ConnectedSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    ProperSpace M := by
  let := inducedMetricSpace g
  exact proper_of_compact

theorem inducedEMetricSpace_isRiemannianManifold [T3Space M] (g : SmoothRiemannianMetric I M) :
    letI := inducedEMetricSpace g
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I M := by
  let := inducedEMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨fun _ _ => rfl⟩

theorem inducedMetricSpace_isRiemannianManifold [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I M := by
  let := inducedMetricSpace g
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨fun _ _ => rfl⟩

theorem isContinuousRiemannianBundle_of_smoothRiemannianMetric (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  exact ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩

theorem isMetricNorm_of_smoothRiemannianMetric (g : SmoothRiemannianMetric I M) :
    letI : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := I) (M := M) g :=
  DifferentialGeometry.Geometry.Riemannian.isMetricNorm_of_riemannianBundle (I := I) g

theorem inducedMetricSpace_riemannian [T3Space M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    IsRiemannianManifold I M ∧
      DifferentialGeometry.Geometry.Riemannian.IsMetricNorm (I := I) (M := M) g ∧
      IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
  ⟨inducedMetricSpace_isRiemannianManifold g, isMetricNorm_of_smoothRiemannianMetric g,
    isContinuousRiemannianBundle_of_smoothRiemannianMetric g⟩

end DifferentialGeometry

end
