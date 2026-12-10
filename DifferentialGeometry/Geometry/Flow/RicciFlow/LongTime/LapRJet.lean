module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLaplacian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantCurvature

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem lapR_le_jet :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : Type) [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
      [IsManifold ThreeModel ∞ N] [T2Space N]
      {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := N)),
      IsSolutionOn (I := ThreeModel) S D →
      ∀ (t : ℝ) (x : N), t ∈ D.carrier →
        |DifferentialGeometry.Geometry.Operator.Family.laplacianAt (I := ThreeModel) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := ThreeModel) S) t (S.scalar t) x| ≤
          c * Real.sqrt (DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvDerivNormSq
            (I := ThreeModel) 2 (S.metric t) x) := by
  refine ⟨(3 : ℝ) ^ 6, by positivity, ?_⟩
  intro N _ _ _ _ D S _ t x _
  have : IsManifold ThreeModel 1 N :=
    IsManifold.of_le (I := ThreeModel) (M := N) (n := ∞) (by decide)
  have : IsManifold ThreeModel 2 N :=
    IsManifold.of_le (I := ThreeModel) (M := N) (n := ∞) (by decide)
  have hrank : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by rw [hrank]; norm_num⟩
  have h := DifferentialGeometry.RicciFlow.Estimates.abs_laplacian_scalar_le_second_curvature
    (I := ThreeModel) (M := N) S t x
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, hrank] at h
  simpa using h

end DifferentialGeometry.RicciFlow.LongTime
