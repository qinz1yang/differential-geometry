module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.Defs

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori
universe u



theorem torusMap_cast {C : CompactCarrier.{u}} {n m : ℕ}
    (hn : n = m) (E : BoundaryTori C n) (i : Fin m) (t : Torus) :
    (hn ▸ E).torusMap i t = E.torusMap (Fin.cast hn.symm i) t := by
  cases hn
  rfl

theorem torusMap_isEmbedding {C : CompactCarrier.{u}} {n : ℕ}
    (T : BoundaryTori C n) (i : Fin n) : _root_.Topology.IsEmbedding (T.torusMap i) := by
  apply ((T.torusMap_smooth i).continuous.isClosedEmbedding ?_).isEmbedding
  intro x y h
  exact congrArg Prod.fst ((T.collar i).toOpenPartialHomeomorph.injOn
    (T.zero_mem_collarSource i x) (T.zero_mem_collarSource i y) h)



end DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.BoundaryTori
