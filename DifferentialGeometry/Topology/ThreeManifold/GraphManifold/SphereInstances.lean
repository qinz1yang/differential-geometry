module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.RawGraphPresentationSphereSummand

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

theorem rawGraphPresentation_sphereSummand_of_isPrime
    {M P : ConnectedClosedOrientedManifold.{u} 3} (hM : DifferentialGeometry.Topology.ThreeManifold.IsPrime M)
    (G : RawGraphPresentation (NoCuts.carrier M)) (S : DifferentialGeometry.Topology.SphereSummand M P) :
    Nonempty (RawGraphPresentation (NoCuts.carrier P)) :=
  nonempty_rawGraphPresentation_of_sphereSummand_of_isPrime
    standardThreeSphereLiftRawGraphPresentation hM G S

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
