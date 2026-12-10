module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Operator.GradientEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem scalar_le_four_mul_max_of_gradient_bound_of_max_pos (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : M}
    (hgrad : ∀ w, qcan < S.scalar t w → ∀ v : TangentSpace I w,
      |Evolution.Curvature.scalarDifferential (I := I) S t w v| ≤
        Cgrad * S.scalar t w * Real.sqrt (S.scalar t w) *
          Real.sqrt ((S.metric t).inner w v v))
    (hmax : 0 < max (S.scalar t x) qcan)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (S.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) (S.metric t) x r) :
    S.scalar t y ≤ 4 * max (S.scalar t x) qcan := by
  exact DifferentialGeometry.Geometry.Operator.le_four_mul_max_of_gradient_bound
    (S.metric t) (fun w => S.scalar t w)
    (scalarSmoothOfSolution (I := I) S t) Cgrad.coe_nonneg hgrad hmax hr hy

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_le_four_mul_max_of_gradient_bound_at_time_of_max_pos
    {Cgrad : ℝ≥0} {qcan t r : ℝ} {x y : P.Carrier}
    (hgrad : ∀ w, qcan < G.flow.scalar t w → ∀ v : TangentSpace ThreeManifold.CapCore.ThreeSpaceModel w,
      |Evolution.Curvature.scalarDifferential G.flow t w v| ≤
        Cgrad * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
          Real.sqrt ((G.flow.metric t).inner w v v))
    (hmax : 0 < max (G.flow.scalar t x) qcan)
    (hr : (Cgrad : ℝ) * r * Real.sqrt (max (G.flow.scalar t x) qcan) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := ThreeManifold.CapCore.ThreeSpaceModel) (G.flow.metric t) x r) :
    G.flow.scalar t y ≤ 4 * max (G.flow.scalar t x) qcan := by
  have : IsManifold ThreeManifold.CapCore.ThreeSpaceModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  exact Surgery.Topology.scalar_le_four_mul_max_of_gradient_bound_of_max_pos G.flow hgrad hmax hr hy



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
