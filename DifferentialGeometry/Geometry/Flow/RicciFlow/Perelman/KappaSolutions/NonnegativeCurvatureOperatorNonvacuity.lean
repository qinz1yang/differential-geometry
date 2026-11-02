import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimHarnackCollapseBoundReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornStructure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalDerivativeLocalCurvatureBound
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimInstance
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u uE uH

theorem euclideanFlatFlow_scalarBounded :
    PointedFlowScalarBounded (I := ThreeSpaceModel) euclideanFlatFlow 0 := by
  intro t _ht x
  have h : euclideanFlatFlow.S.scalar t x = 0 := by
    simp only [euclideanFlatFlow, SolutionOn.const, SolutionOn.scalar, SolutionFamily.scalar]
    exact DifferentialGeometry.Geometry.euclideanMetric_scalarCurvature x
  rw [h]
  exact ⟨le_rfl, le_rfl⟩

theorem euclideanFlatFlow_scalarBounded_and_nonnegativeCurvatureOperator :
    PointedFlowScalarBounded (I := ThreeSpaceModel) euclideanFlatFlow 0 ∧
      ∀ t : ℝ, PointedFlowNonnegativeCurvatureOperator (I := ThreeSpaceModel) euclideanFlatFlow t :=
  ⟨euclideanFlatFlow_scalarBounded, euclideanFlatFlow_nonnegativeCurvatureOperator⟩

theorem exists_scalarBounded_and_nonnegativeCurvatureOperator_of_isAncientKappaSolution
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) :
    (∃ C : ℝ, PointedFlowScalarBounded (I := I) F C) ∧
      ∀ t ∈ D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) F t :=
  ⟨hF.globalScalarBound, hF.nonnegativeCurvatureOperator⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
