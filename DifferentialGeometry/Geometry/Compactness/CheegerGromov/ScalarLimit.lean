module

public import Mathlib.Order.Filter.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

@[expose] public section

noncomputable section
open scoped Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter
open DifferentialGeometry.Geometry.Curvature

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem metricScalarAt_limit_le_of_eventually_le
    {X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P f)
    (conv : MetricConvergenceData F)
    (hcanonical : ∀ k, conv.domain k =
      CanonicalMetricCompactness.canonicalSourceData F k)
    (C : ℝ) (h : ∀ x : P.M, ∀ᶠ i in Filter.atTop,
      metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) (X.obj (f i)).metric (F.partialDiffeomorph i x) ≤ C) :
    ∀ x : P.M, metricScalarAt (I := Topology.Manifold.ThreeSpaceModel) P.metric x ≤ C :=
  fun x => le_of_tendsto
    (DifferentialGeometry.CheegerGromovCompactness.pointedScalar_tendsto_of_metricCG_canonical_domains
      (I := Topology.Manifold.ThreeSpaceModel) (X := X) (L := P) (subseq := f) (Phi := F) conv hcanonical x)
    (h x)

end DifferentialGeometry.CheegerGromovCompactness
