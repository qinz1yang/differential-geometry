module

public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Geometry.Thurston.ModelAtlas.Composition
public import DifferentialGeometry.Geometry.Thurston.ModelAtlas.SurjectiveDescent
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

public section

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

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem ModelAtlas.descendedMetric
    [FiniteDimensional ℝ E] [T2Space M] [T2Space Q]
    {g : SmoothRiemannianMetric I M} {k : SmoothRiemannianMetric K P}
    (hg : ModelAtlas g k) (f : M → Q) (hf : IsLocalDiffeomorph I I ∞ f)
    (hsurj : Function.Surjective f) (hcompat : metricFiberCompatible g f hf) :
    ModelAtlas (DifferentialGeometry.descendedMetric g f hf hsurj hcompat) k := by
  apply hg.descend hf hsurj
  intro x v w
  have hp := congrArg (fun m : SmoothRiemannianMetric I M => m.inner x v w)
    (localPullMetric_descendedMetric g f hf hsurj hcompat)
  simpa only [localPullMetric_inner] using hp

theorem CompleteModelAtlas.descendedMetric
    [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [T2Space Q] [SigmaCompactSpace Q]
    {g : SmoothRiemannianMetric I M} {k : SmoothRiemannianMetric K P}
    (hg : CompleteModelAtlas g k) (f : M → Q) (hf : IsLocalDiffeomorph I I ∞ f)
    (hcover : IsCoveringMap f) (hsurj : Function.Surjective f)
    (hcompat : metricFiberCompatible g f hf) :
    CompleteModelAtlas (DifferentialGeometry.descendedMetric g f hf hsurj hcompat) k :=
  hg.descend hf hcover hsurj (localPullMetric_descendedMetric g f hf hsurj hcompat)

end DifferentialGeometry.Geometry
