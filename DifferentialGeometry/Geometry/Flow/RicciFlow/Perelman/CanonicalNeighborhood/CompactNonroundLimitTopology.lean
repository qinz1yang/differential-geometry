module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactAncientTopology
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

section
set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
open KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem nonempty_positiveComponent_of_compact_nonround_pointed_limit
    (X : ℕ → PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    {kappa : ℕ → ℝ} (hX : ∀ i, IsAncientKappaSolution (kappa i) (X i))
    (hnotround : ∀ i, ¬ IsShrinkingSphericalSpaceFormFlow (X i))
    (orient : ∀ i, TangentOrientationSection (X i).M)
    (L : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel) [CompactSpace L.M]
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps ⟨fun i => (X i).atTime 0⟩ L phi) :
    Nonempty (Geometry.Neck.PositiveComponent (univ : Set L.M)) := by
  obtain ⟨N, hN⟩ := compactLimit_eventually_globalizes Phi (inferInstance : CompactSpace L.M)
    (fun i => (hX (phi i)).connected)
  obtain ⟨_hsrc, _htgt, e, _he, _hei, _hbase, hcompact⟩ := hN N le_rfl
  let _ : CompactSpace (X (phi N)).M := hcompact
  obtain ⟨data⟩ := nonempty_positiveComponent_of_compact_nonround_ancientKappa
    (X (phi N)) (hX (phi N)) (hnotround (phi N)) (orient (phi N))
  obtain ⟨data'⟩ := Geometry.Neck.positiveComponent_transport_of_partialDiffeomorph_lift data e.symm.toPartialDiffeomorph (subset_univ _)
  have himage : e.symm.toPartialDiffeomorph '' (univ : Set ((X (phi N)).atTime 0).M) = univ := by
    change e.symm '' (univ : Set ((X (phi N)).atTime 0).M) = univ
    rw [image_univ]
    exact e.symm.surjective.range_eq
  exact ⟨himage ▸ data'⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
