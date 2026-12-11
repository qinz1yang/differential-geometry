module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
public import DifferentialGeometry.Geometry.Neck.CylinderReference

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.SphereSeparation
  (SphereSides smoothSphereSidesOpenThreeSpace)

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem nonempty_sphereSides_range_coe_sphere :
    Nonempty (SphereSides (Set.range (fun x : Sphere 2 => (x : ThreeSpace)))) :=
  ⟨(smoothSphereSidesOpenThreeSpace (fun x : Sphere 2 => (x : ThreeSpace))
    (@isSmoothEmbedding_coe_sphere ThreeSpace inferInstance inferInstance 2
      (⟨by simp⟩ : Fact (Module.finrank ℝ ThreeSpace = 2 + 1)))
    (Diffeomorph.refl (𝓘(ℝ, ThreeSpace)) ThreeSpace ∞)).toSphereSides⟩

theorem sphere_separation_of_diffeomorph_euclidean
    (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M ThreeSpace ∞)
    (f : Sphere 2 → P.M) (he : Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f) :
    ¬ IsPreconnected (Set.range f)ᶜ ∧
      ∀ p z : P.M, p ∉ Set.range f → z ∉ Set.range f →
        ∀ c : TransversePath p z (Set.range f),
          (c.intersection = 1 ∨ c.intersection = -1) →
            z ∉ connectedComponentIn (Set.range f)ᶜ p :=
  open_nonnegative_sphere_separation P f (smoothSphereSidesOpenThreeSpace f he ψ).toTwoSidedSeparation

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood
