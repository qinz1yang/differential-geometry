import DifferentialGeometry.Geometry.Thurston.ZeroCutHyperbolic
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.UnionGeometry

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

def componentGeometry (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i)) :
    (componentCarrier D.carrier D.components i).InteriorGeometry ⊤ :=
  DifferentialGeometry.Topology.ThreeManifold.Seifert.transportInteriorGeometry
    (DifferentialGeometry.Topology.ThreeManifold.Seifert.componentInteriorDiffeomorph D.carrier D.components i) g

def pieceGeometry (i : Fin D.components.count)
    (g : (componentCarrier D.carrier D.components i).InteriorGeometry ⊤) :
    D.carrier.InteriorGeometry (D.components.piece i) :=
  DifferentialGeometry.Topology.ThreeManifold.Seifert.transportInteriorGeometry
    (DifferentialGeometry.Topology.ThreeManifold.Seifert.componentInteriorDiffeomorph D.carrier D.components i).symm g

theorem componentGeometry_model (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i)) :
    letI := Manifold.interiorChartedSpace (componentCarrier D.carrier D.components i).model ∞
      (M := (componentCarrier D.carrier D.components i).pieceInterior ⊤)
    letI := Manifold.interiorIsManifold (componentCarrier D.carrier D.components i).model ∞
      (M := (componentCarrier D.carrier D.components i).pieceInterior ⊤)
    letI := Manifold.interiorChartedSpace D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    letI := Manifold.interiorIsManifold D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    (D.componentGeometry i g).model = g.model :=
  rfl

theorem pieceGeometry_model (i : Fin D.components.count)
    (g : (componentCarrier D.carrier D.components i).InteriorGeometry ⊤) :
    letI := Manifold.interiorChartedSpace (componentCarrier D.carrier D.components i).model ∞
      (M := (componentCarrier D.carrier D.components i).pieceInterior ⊤)
    letI := Manifold.interiorIsManifold (componentCarrier D.carrier D.components i).model ∞
      (M := (componentCarrier D.carrier D.components i).pieceInterior ⊤)
    letI := Manifold.interiorChartedSpace D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    letI := Manifold.interiorIsManifold D.carrier.model ∞
      (M := D.carrier.pieceInterior (D.components.piece i))
    (D.pieceGeometry i g).model = g.model :=
  rfl

def geometryOfComponents
    (G : ∀ i, (componentCarrier D.carrier D.components i).InteriorGeometry ⊤) :
    D.components.Geometry :=
  fun i => D.pieceGeometry i (G i)

def geometricDecompositionOfComponents
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (G : ∀ i, (componentCarrier D.carrier D.components i).InteriorGeometry ⊤) :
    GeometricDecomposition M :=
  D.toGeometricDecomposition incompressible (D.geometryOfComponents G)

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem exists_prime_geometric_decomposition_of_isPrime_of_geometry
    (M : ConnectedClosedOrientedManifold.{u} 3) (hM : IsPrime M) (D : TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (geometry : D.components.Geometry) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  refine ⟨PrimeDecomposition.ofIsPrime M hM, ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact ⟨D.toGeometricDecomposition incompressible geometry⟩
  · exact absurd hn (by simp [PrimeDecomposition.ofIsPrime_factors])

theorem exists_prime_geometric_decomposition_of_zeroCut_of_hyperbolic
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (h : D.boundary.count = 0) (i : Fin D.components.count)
    (hyperbolic : ∃ g : D.carrier.InteriorGeometry (D.components.piece i),
      letI := Manifold.interiorChartedSpace D.carrier.model ∞
        (M := D.carrier.pieceInterior (D.components.piece i))
      letI := Manifold.interiorIsManifold D.carrier.model ∞
        (M := D.carrier.pieceInterior (D.components.piece i))
      g.model = .hyperbolic) :
    ∃ P : PrimeDecomposition M,
      ∀ j : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get j)) := by
  obtain ⟨g, hg⟩ := hyperbolic
  exact exists_prime_geometric_decomposition_of_zeroCut_hyperbolic M D h i g hg

end DifferentialGeometry.Topology.ThreeManifold
