module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
public import DifferentialGeometry.Topology.Connected.BoundaryCollarComponent
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCapping
public import DifferentialGeometry.Topology.ThreeManifold.NestedBallRecapping
public import DifferentialGeometry.Topology.ThreeManifold.SphereBallAvoidingPoint
public import DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Pointwise
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.CutCapExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.Irreducible

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition

universe u

theorem isIrreducible_or_sphereTwoTimesCircle_of_isPrime
    {M : ConnectedClosedOrientedManifold.{u} 3} (hM : ThreeManifold.IsPrime M) :
    ThreeManifold.IsIrreducible M ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.toClosedOrientedManifold) ∨
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
        sphereTwoTimesCircleLift.ulift.{0, u}.opposite.toClosedOrientedManifold) :=
  isIrreducible_or_orientedDiffeomorph_sphereTwoTimesCircle_of_isPrime ThreeManifold.sphereTubeExtension
    ThreeManifold.sphereSystemCapping ThreeManifold.capSideBallRecognition hM

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition
