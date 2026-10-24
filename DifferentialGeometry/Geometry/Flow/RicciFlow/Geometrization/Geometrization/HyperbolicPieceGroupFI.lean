import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCusps
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.HyperbolicPieceGroup
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionZeroCut
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.HyperbolicPieceGroupFI
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Thurston.ZeroCutHyperbolic

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Set Topology
open DifferentialGeometry.Topology (componentCarrier TorusDecomposition)
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (G : TorusPresentation W) (i : Fin G.components.count)

end DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

namespace DifferentialGeometry.Topology.ThreeManifold

theorem isPrime_of_forall_hyperbolic (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (hyperbolic : ∀ i : Fin D.components.count,
      ∃ g : D.carrier.InteriorGeometry (D.components.piece i),
        letI := Manifold.interiorChartedSpace D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        letI := Manifold.interiorIsManifold D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        g.model = .hyperbolic) : IsPrime M := by
  by_cases h : D.boundary.count = 0
  · obtain ⟨g, hg⟩ := hyperbolic ⟨0, D.components.count_pos⟩
    exact isPrime_of_zeroCut_hyperbolic M D h _ g hg
  · obtain ⟨δ, hδ, hδ1, hdisj⟩ := D.exists_width
    let P := D.decompositionPresentationOfWidth hδ hδ1 hdisj
    have hvert : ∀ i (x : P.presentation.components.piece i),
        DifferentialGeometry.Topology.ThreeManifold.Seifert.IndecomposableNoncyclic
          (FundamentalGroup (P.presentation.components.piece i) x) := fun i x =>
      indecomposableNoncyclic_of_hyperbolic_component M D hinj (Nat.pos_of_ne_zero h) i
        (hyperbolic i).choose (hyperbolic i).choose_spec x
    exact isPrime_of_freelyIndecomposable M (chosenPoint M)
      (P.presentation.indecomposableNoncyclic_of_vertex P.presentation.externalCount_eq_zero
        (P.pieceBoundaryTori_incompressible hinj) hvert (chosenPoint M)).1

theorem exists_prime_geometric_decomposition_of_forall_hyperbolic_incompressible
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (hyperbolic : ∀ i : Fin D.components.count,
      ∃ g : D.carrier.InteriorGeometry (D.components.piece i),
        letI := Manifold.interiorChartedSpace D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        letI := Manifold.interiorIsManifold D.carrier.model ∞
          (M := D.carrier.pieceInterior (D.components.piece i))
        g.model = .hyperbolic) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) :=
  exists_prime_geometric_decomposition_of_forall_hyperbolic M D hinj hyperbolic fun _ =>
    isPrime_of_forall_hyperbolic M D hinj hyperbolic

end DifferentialGeometry.Topology.ThreeManifold
