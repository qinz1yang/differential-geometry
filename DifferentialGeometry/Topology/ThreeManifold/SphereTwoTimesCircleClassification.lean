module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.StandardFactors
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SeamOrientationGlue
public import DifferentialGeometry.Topology.Ehresmann.CircleFibreTransportApplications
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderClosing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology

theorem nonempty_diffeomorph_sphereTwoTimesCircle_of_orientedSphereBundle {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] (o : ManifoldOrientation (𝓡 3) M 3)
    (p : M → Circle) (hp : ContMDiff (𝓡 3) (𝓡 1) ∞ p)
    (hsub : ∀ x, Surjective (mfderiv (𝓡 3) (𝓡 1) p x))
    (f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (hr : range f = p ⁻¹' {1}) :
    Nonempty (M ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  obtain ⟨A, P, φ, hA, hP, h0, h1, hmeet, hcover⟩ :=
    Ehresmann.CircleFibre.exists_circleSlabs p hp hsub f hf hr
  exact DoubleCylinder.nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs
    (Manifold.smoothOrientationOfManifoldOrientation (𝓡 3)
      (DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.SeamOrientation.reindexManifoldOrientation (𝓡 3) (finCongr o.dimension_eq.symm) o))
    A P φ (Diffeomorph.refl (𝓡 2) _ ∞) hA hP h0 h1 hmeet hcover


end DifferentialGeometry.Topology
