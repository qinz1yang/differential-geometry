module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLaplacian
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeBridge
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

theorem lapR_le_jet :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : Type) [TopologicalSpace N] [ChartedSpace ThreeSpace N]
      [IsManifold ThreeModel ∞ N] [T2Space N]
      {D : RealTimeInterval} (S : SolutionOn (I := ThreeModel) (M := N) D),
      IsSolutionOn (I := ThreeModel) S →
      ∀ (t : ℝ) (x : N), t ∈ D.carrier →
        |laplacianAt (I := ThreeModel) (flowG (I := ThreeModel) S) t (S.scalar t) x| ≤
          c * Real.sqrt (DifferentialGeometry.CheegerGromovCompactness.curvDerivNormSq
            (I := ThreeModel) 2 (S.base.metric t) x) := by
  refine ⟨(3 : ℝ) ^ 6, by positivity, ?_⟩
  intro N _ _ _ _ D S _ t x _
  have : IsManifold ThreeModel 1 N :=
    IsManifold.of_le (I := ThreeModel) (M := N) (n := ∞) (by decide)
  have : IsManifold ThreeModel 2 N :=
    IsManifold.of_le (I := ThreeModel) (M := N) (n := ∞) (by decide)
  have hrank : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by rw [hrank]; norm_num⟩
  have h := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.abs_laplacian_scalar_le_second_curvature
    (I := ThreeModel) (M := N) S t x
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, hrank] at h
  simpa using h

end DifferentialGeometry.RicciFlow.LongTime
