module

public import DifferentialGeometry.Geometry.Comparison.HopfRinow.CompactBall
public import DifferentialGeometry.Geometry.Exponential.Defs
public import DifferentialGeometry.Geometry.Geodesic.Flow.VelocityLift

public section

noncomputable section

open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Exponential




open DifferentialGeometry.Geometry.Geodesic.Maximal
open DifferentialGeometry.Geometry.Comparison.HopfRinow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem mem_expDomain_of_isCompact_closedEBall
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) (v : TangentSpace I x) {r : ℝ}
    (hv : Real.sqrt (g.inner x v v) < r)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall x (ENNReal.ofReal r))) :
    v ∈ expDomain (I := I) g x := by
  obtain ⟨gamma, J, hJ_open, hJ_conn, h0, h1, hgeo, hcont, hgamma0, hvel⟩ :=
    exists_isGeodesicOn_of_isCompact_closedEBall (I := I) g hEnorm x v hv hcpt
  have hlift0 :
      velocityLift (I := I) gamma 0 =
        (⟨x, v⟩ : TangentBundle I M) := by
    apply TotalSpace.ext hgamma0
    exact heq_of_eq hvel
  have hinit : IsGeodesicOnWithInitial (I := I) g gamma J x v :=
    ⟨velocityLift (I := I) gamma, DifferentialGeometry.velocityLift_proj (I := I) gamma,
      hlift0, Geodesic.Flow.isMIntegralCurveOn_velocityLift (I := I) g hJ_open hgeo hcont⟩
  rw [mem_expDomain_iff]
  exact ⟨gamma, J, hJ_open, hJ_conn, h0, h1, hinit⟩




end DifferentialGeometry.Geometry.Exponential

end
