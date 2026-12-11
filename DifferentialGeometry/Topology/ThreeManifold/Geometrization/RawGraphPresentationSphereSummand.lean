module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere

public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization

universe u

theorem nonempty_rawGraphPresentation_of_sphereSummand_of_isPrime
    {M P : ConnectedClosedOrientedManifold.{u} 3} (hM : DifferentialGeometry.Topology.ThreeManifold.IsPrime M)
    (G : GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P) :
    Nonempty (GraphPresentation.RawGraphPresentation (Geometrization.carrier P)) := by
  have h := diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime hM
    S.reconstruction S.index
  rw [S.factor_eq] at h
  rcases h with hf | hg
  · obtain ⟨f⟩ := hf
    obtain ⟨g⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph P f
    exact ⟨GraphManifold.standardThreeSphereLiftRawGraphPresentation.transport g.symm.1 g.symm.2⟩
  · obtain ⟨g⟩ := hg
    exact ⟨G.transport g.symm.1 g.symm.2⟩

end DifferentialGeometry.Topology.ThreeManifold.Geometrization
