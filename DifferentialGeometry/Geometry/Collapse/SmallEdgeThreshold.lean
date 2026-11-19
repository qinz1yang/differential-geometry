module

public import DifferentialGeometry.Geometry.Collapse.EdgeRowSequence
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Topology.Manifold.SmallTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set Bundle Metric Function WithLp
open DifferentialGeometry.Manifold.RegularLevel
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.MetricGeometry
open scoped Manifold ContDiff NNReal ENNReal Topology

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓡 3

section CanonicalBundles

variable {M : Type u} [mM : MetricSpace M] [cM : ChartedSpace E3 M]
  [sM : IsManifold I3 ∞ M] (S : SmallManifoldModel (I := I3) M)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

@[instance_reducible] def _root_.DifferentialGeometry.Manifold.SmallManifoldModel.riemannianBundle
    (g : SmoothRiemannianMetric I3 M) :
    RiemannianBundle (fun x : S.Carrier => TangentSpace I3 x) :=
  ⟨(S.metric g).toRiemannianMetric⟩

theorem smallModel_edgeManifold (g : SmoothRiemannianMetric I3 M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) :
    letI := S.metricSpace
    letI := S.riemannianBundle g
    IsRiemannianManifold I3 S.Carrier := by
  let smallMetric := S.metricSpace
  let smallBundle := S.riemannianBundle g
  let : IsContinuousRiemannianBundle E3 (fun x : S.Carrier => TangentSpace I3 x) :=
    Bundle.instIsContinuousRiemannianBundle ((S.metric g).toContinuousRiemannianMetric)
  have hnorm : IsMetricNorm (S.metric g) := isMetricNorm_of_riemannianBundle (S.metric g)
  refine ⟨fun x y => ?_⟩
  rw [← riemannianEDistOf_eq_riemannianEDist (S.metric g) hnorm,
    S.metric_aligned g hmetric, edist_dist]

omit sM in
def _root_.DifferentialGeometry.Manifold.SmallManifoldModel.edgeFibreHomeomorph
    (O : TopologicalSpace.Opens S.Carrier) (Δ : ℝ) (F f ρ : M → ℝ) :
    {y : O // (f ∘ S.diffeo) y = 0 ∧
      0 ≤ 4 * Δ - edgeRowHeight Δ (F ∘ S.diffeo) (ρ ∘ S.diffeo) y} ≃ₜ
    {y : S.diffeo '' (O : Set S.Carrier) // f y = 0 ∧
      0 ≤ 4 * Δ - edgeRowHeight Δ F ρ y} :=
  (S.diffeo.toHomeomorph.image (O : Set S.Carrier)).subtype (fun _y => Iff.rfl)

end CanonicalBundles

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

end DifferentialGeometry.Geometry.Collapse
