module

public import DifferentialGeometry.Geometry.Comparison.Soul.DistanceGradient
public import DifferentialGeometry.Geometry.Comparison.Soul.NoncriticalDistance
public import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
public import DifferentialGeometry.Geometry.Comparison.Soul.DistanceGradientPerturbation

@[expose] public section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


theorem one_sub_le_norm_gradFun_and_le_one_add_on (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (p : M) {ε : ℝ} (hε : 0 ≤ ε) {F : M → ℝ}
    (hlip : ∀ x y, |(F x - dist x p) - (F y - dist y p)| ≤ ε * dist x y) {W : Set M}
    (hW : IsOpen W) (hpW : p ∉ W) (hF : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W) :
    ∀ q ∈ W, 1 - ε ≤ Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ∧
      Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε := fun q hq =>
  one_sub_le_norm_gradFun_and_le_one_add g hEnorm p hε hlip (fun h => hpW (h ▸ hq))
    ((hF.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))

end DifferentialGeometry.Geometry.Collapse
