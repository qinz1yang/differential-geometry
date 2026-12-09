module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Family.Pullback
public import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross.Defs
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs

@[expose] public section

section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry
namespace RicciFlow

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

def SolutionFamily.pullback [T2Space M]
    (S : SolutionFamily (I := J) (M := N)) (Φ : M ≃ₘ⟮I, J⟯ N) :
    SolutionFamily (I := I) (M := M) :=
  { metric := fun t => Diffeomorph.pullbackMetricCross (S.metric t) Φ }

variable [T2Space M] [T2Space N]
variable [BoundarylessManifold I M] [BoundarylessManifold J N]

theorem SolutionFamily.pullback_scalar
    (S : SolutionFamily (I := J) (M := N)) (Φ : M ≃ₘ⟮I, J⟯ N) (t : ℝ) (x : M) :
    (SolutionFamily.pullback S Φ).scalar t x = S.scalar t (Φ x) := by
  simp only [SolutionFamily.scalar, SolutionFamily.pullback]
  exact metricScalar_cross (S.metric t) Φ x

end Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

end RicciFlow
end DifferentialGeometry

end

end
section

set_option autoImplicit false

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]
  {D : Geometry.Curvature.RealTimeInterval}

end DifferentialGeometry.RicciFlow

end
