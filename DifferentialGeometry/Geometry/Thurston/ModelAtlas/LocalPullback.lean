module

public import DifferentialGeometry.Geometry.Thurston.ModelAtlas
public import DifferentialGeometry.Geometry.Metric.ModelAtlas.LocalPullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E F G H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ G H''}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]

theorem ModelAtlas.localPullMetric [FiniteDimensional ℝ E] [T2Space M]
    {h : SmoothRiemannianMetric J N} {k : SmoothRiemannianMetric K P}
    (hh : ModelAtlas h k) (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) :
    ModelAtlas (DifferentialGeometry.localPullMetric h f hf) k := by
  apply hh.pullback_of_localDiffeomorph hf
  intro x v w
  exact (localPullMetric_inner h f hf x v w).symm

end DifferentialGeometry.Geometry
