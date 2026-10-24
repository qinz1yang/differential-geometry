import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionGraph
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionHyperbolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.PrimeGeometricDecompositionGraph
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.PrimeGeometricDecompositionHyperbolic
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.Manifold.InteriorAtlas
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Prime
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothTorusReconstruction
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Interfaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_prime_geometric_decomposition_of_hyperbolicOrGraph_of_count_eq_zero
    (hgraph : ∀ N : ConnectedClosedOrientedManifold.{u} 3,
      RawGraphPresentation (NoCuts.carrier N) → Geometrizes N)
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (h : D.boundary.count = 0)
    (pieces : ∀ i : Fin D.components.count,
      (∃ g : D.carrier.InteriorGeometry (D.components.piece i),
        letI := Manifold.interiorChartedSpace D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        letI := Manifold.interiorIsManifold D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        g.model = .hyperbolic) ∨
      Nonempty (RawGraphPresentation (componentCarrier D.carrier D.components i))) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  rcases pieces ⟨0, D.components.count_pos⟩ with hyp | hG
  · exact exists_prime_geometric_decomposition_of_zeroCut_of_hyperbolic M D h _ hyp
  · obtain ⟨G⟩ := hG
    exact exists_prime_geometric_decomposition_of_geometrizes
      (geometrizes_of_zeroCut_graph hgraph M D h _ G)

theorem exists_prime_geometric_decomposition_of_hyperbolicOrGraph_of_count_eq_zero_of_inputs
    (hP : GraphPrimeStructure.{u}) (hS : DifferentialGeometry.Topology.ThreeManifold.Seifert.SeifertRefinement.{u})
    (hT : DifferentialGeometry.Topology.ThreeManifold.Seifert.ClosedTriangleBlockGeometry.{u})
    (hU : DifferentialGeometry.Topology.ThreeManifold.Seifert.GoodBlockUnionGeometry.{u})
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (h : D.boundary.count = 0)
    (pieces : ∀ i : Fin D.components.count,
      (∃ g : D.carrier.InteriorGeometry (D.components.piece i),
        letI := Manifold.interiorChartedSpace D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        letI := Manifold.interiorIsManifold D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        g.model = .hyperbolic) ∨
      Nonempty (RawGraphPresentation (componentCarrier D.carrier D.components i))) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) :=
  exists_prime_geometric_decomposition_of_hyperbolicOrGraph_of_count_eq_zero
    (geometrizes_of_rawGraphPresentation_of_inputs hP hS hT hU) M D h pieces

theorem exists_prime_geometric_decomposition_of_forall_hyperbolic
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (hyperbolic : ∀ i : Fin D.components.count,
      ∃ g : D.carrier.InteriorGeometry (D.components.piece i),
        letI := Manifold.interiorChartedSpace D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        letI := Manifold.interiorIsManifold D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        g.model = .hyperbolic)
    (prime : 0 < D.boundary.count → IsPrime M) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  by_cases h : D.boundary.count = 0
  · exact exists_prime_geometric_decomposition_of_zeroCut_of_hyperbolic M D h _
      (hyperbolic ⟨0, D.components.count_pos⟩)
  · exact exists_prime_geometric_decomposition_of_isPrime_of_geometry M
      (prime (Nat.pos_of_ne_zero h)) D incompressible fun i => (hyperbolic i).choose

end DifferentialGeometry.Topology.ThreeManifold
