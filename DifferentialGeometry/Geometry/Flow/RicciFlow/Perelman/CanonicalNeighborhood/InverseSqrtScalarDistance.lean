module

public import DifferentialGeometry.Geometry.Metric.InverseSqrtGradientBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Analysis.Calculus (realTangentOne)
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem inv_sqrt_sub_inv_sqrt_scalar_le_of_threshold_gradient_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {C q m s r : ℝ} {x y : M} (hC : 0 ≤ C) (hqm : q < m)
    (hgrad : ∀ z, q < S.scalar s z → ∀ v : TangentSpace I z,
      |scalarDifferential (I := I) S s z v| ≤
        C * S.scalar s z * Real.sqrt (S.scalar s z) *
          Real.sqrt ((S.base.metric s).inner z v v))
    (hx : m ≤ S.scalar s x) (hy : S.scalar s y ≤ m) (hr : 0 ≤ r)
    (hxy : y ∈ riemannianClosedBallOf (S.base.metric s) x r) :
    (Real.sqrt m)⁻¹ - (Real.sqrt (S.scalar s x))⁻¹ ≤ C / 2 * r := by
  refine DifferentialGeometry.inv_sqrt_sub_inv_sqrt_le_of_gradient_bound
    (I := I) (g := S.base.metric s) (f := S.scalar s)
    ((scalarSmoothOfSolution (I := I) S s).of_le (by simp)) hC hqm ?_ hx hy hr hxy
  intro z hz v
  exact hgrad z hz v

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
