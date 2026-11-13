module

public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

def MetricSourceCapture {X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel}
    {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
    riemannianBallOf (I := DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.ThreeSpaceModel) (X.obj (f i)).metric (X.obj (f i)).basepoint r ⊆
      (F.partialDiffeomorph i) '' (F.partialDiffeomorph i).source

end DifferentialGeometry.CheegerGromovCompactness
