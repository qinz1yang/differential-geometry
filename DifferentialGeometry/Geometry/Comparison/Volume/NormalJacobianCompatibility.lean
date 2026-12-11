module

public import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityCongruence
public import DifferentialGeometry.Geometry.Comparison.Volume.NormalJacobian
public import DifferentialGeometry.Geometry.Exponential.NormalChartCompatibility

public section

noncomputable section

open Bundle
open scoped ContDiff Topology

namespace DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch

open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem paramGramMatrix_eventuallyEq_normalGramMatrix
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E}
    (hx : ‖x‖ < GaussLemma.expMapC2Radius g p) (hB : x ∈ B.hom.source) :
    paramGramMatrix g B.hom =ᶠ[𝓝 x] normalGramMatrix g p :=
  Analysis.Integration.Measure.paramGramMatrix_eventuallyEq g (B.eventuallyEq_expMapDiffeo hx hB)

theorem paramDensity_eventuallyEq_normalChartDensity
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E}
    (hx : ‖x‖ < GaussLemma.expMapC2Radius g p) (hB : x ∈ B.hom.source) :
    paramDensity g B.hom =ᶠ[𝓝 x] normalChartDensity g p :=
  Analysis.Integration.Measure.paramDensity_eventuallyEq g (B.eventuallyEq_expMapDiffeo hx hB)

theorem paramDensity_ratio_eventuallyEq_normalJacobian
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB0 : (0 : E) ∈ B.hom.source) {x : E}
    (hx : ‖x‖ < GaussLemma.expMapC2Radius g p) (hB : x ∈ B.hom.source) :
    (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) =ᶠ[𝓝 x] normalJacobian g p := by
  have hnum := B.paramDensity_eventuallyEq_normalChartDensity hx hB
  have hden := (B.paramDensity_eventuallyEq_normalChartDensity
    (by simpa using GaussLemma.expMapC2Radius_pos g p) hB0).eq_of_nhds
  filter_upwards [hnum] with v hv
  change paramDensity g B.hom v / paramDensity g B.hom 0 =
    normalChartDensity g p v / normalChartDensity g p 0
  rw [hv, hden]

theorem paramDensity_ratio_eventuallyEq_normalJacobian_zero
    {g : SmoothRiemannianMetric I M} {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB0 : (0 : E) ∈ B.hom.source) :
    (fun v => paramDensity g B.hom v / paramDensity g B.hom 0) =ᶠ[𝓝 (0 : E)] normalJacobian g p :=
  B.paramDensity_ratio_eventuallyEq_normalJacobian hB0
    (by simpa using GaussLemma.expMapC2Radius_pos g p) hB0

end DifferentialGeometry.Geometry.Exponential.Inverse.Branch.ExponentialInverseBranch
