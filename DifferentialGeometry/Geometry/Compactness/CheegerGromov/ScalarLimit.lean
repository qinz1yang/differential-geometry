module

public import Mathlib.Order.Filter.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov

open Filter
open DifferentialGeometry.Geometry.Curvature

universe u

attribute [local instance] CheegerGromov.Pointed.PointedRiemannianManifold.topology
  CheegerGromov.Pointed.PointedRiemannianManifold.charted CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  CheegerGromov.Pointed.PointedRiemannianManifold.t2 CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem metricScalarAt_limit_le_of_eventually_le
    {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {P : CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    {f : ℕ → ℕ} (F : CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps X P f)
    (conv : CheegerGromov.Pointed.Convergence.MetricConvergenceData F)
    (hcanonical : ∀ k, conv.domain k =
      CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F k)
    (C : ℝ) (h : ∀ x : P.M, ∀ᶠ i in Filter.atTop,
      metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.obj (f i)).metric (F.partialDiffeomorph i x) ≤ C) :
    ∀ x : P.M, metricScalarAt (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric x ≤ C :=
  fun x => le_of_tendsto
    (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X := X) (L := P) (subseq := f) (Phi := F) conv hcanonical x)
    (h x)

end DifferentialGeometry.Geometry.Compactness.CheegerGromov
