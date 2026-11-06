module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Set Topology
open DifferentialGeometry.Topology (componentCarrier TorusDecomposition)
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (G : TorusPresentation W) (i : Fin G.components.count)

theorem indecomposableNoncyclic_of_hyperbolic (hports : (G.pieceBoundaryTori i).incompressible)
    (hn : 0 < Fintype.card (G.OwnedSide i))
    (g : G.cutCarrier.InteriorGeometry (G.components.piece i))
    (hg : letI := Manifold.interiorChartedSpace G.cutCarrier.model ∞
            (M := G.cutCarrier.pieceInterior (G.components.piece i))
      letI := Manifold.interiorIsManifold G.cutCarrier.model ∞
        (M := G.cutCarrier.pieceInterior (G.components.piece i))
      g.model = .hyperbolic)
    (x : G.components.piece i) :
    IndecomposableNoncyclic (FundamentalGroup (G.components.piece i) x) := by
  let := Manifold.interiorChartedSpace G.cutCarrier.model ∞
    (M := G.cutCarrier.pieceInterior (G.components.piece i))
  let := Manifold.interiorIsManifold G.cutCarrier.model ∞
    (M := G.cutCarrier.pieceInterior (G.components.piece i))
  have := G.components.interior_connected i
  obtain ⟨p, hp, hsurj, -⟩ := DifferentialGeometry.Geometry.HyperbolicPiece.exists_isCoveringMap_of_hyperbolic' g hg
  have : Nonempty (Fin (Fintype.card (G.OwnedSide i))) := ⟨⟨0, hn⟩⟩
  let s₀ : Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  have hinj : ∀ m, Function.Injective (FundamentalGroup.map
      (DifferentialGeometry.Geometry.HyperbolicPiece.collarTorus (DifferentialGeometry.Topology.BoundaryTori.isOpenEmbedding_collarChart G i m) s₀) (1, 1)) :=
    fun m => G.injective_interiorCollarTorus i (s := 1 / 4) (by norm_num) (by norm_num) hports m
      (1, 1)
  obtain ⟨y⟩ := (inferInstance : Nonempty (G.cutCarrier.pieceInterior (G.components.piece i)))
  exact G.indecomposableNoncyclic_piece_of_interior i hports hn y
    (DifferentialGeometry.Geometry.HyperbolicPiece.freelyIndecomposable_of_cuspCollars hp hsurj (G.collarChart i)
      (DifferentialGeometry.Topology.BoundaryTori.isOpenEmbedding_collarChart G i) (DifferentialGeometry.Topology.BoundaryTori.disjoint_range_collarChart G i)
      (DifferentialGeometry.Topology.BoundaryTori.isClosed_collarChart_image_half G i) (DifferentialGeometry.Topology.BoundaryTori.isCompact_collarChart_core G i) s₀ hinj y) x

end DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

namespace DifferentialGeometry.Topology.ThreeManifold

theorem indecomposableNoncyclic_of_hyperbolic_component
    (M : ConnectedClosedOrientedManifold.{u} 3) (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (hpos : 0 < D.boundary.count) (i : Fin D.components.count)
    (g : D.carrier.InteriorGeometry (D.components.piece i))
    (hg : letI := Manifold.interiorChartedSpace D.carrier.model ∞
            (M := D.carrier.pieceInterior (D.components.piece i))
      letI := Manifold.interiorIsManifold D.carrier.model ∞
        (M := D.carrier.pieceInterior (D.components.piece i))
      g.model = .hyperbolic)
    (x : (componentCarrier D.carrier D.components i).Carrier) :
    DifferentialGeometry.Topology.ThreeManifold.Seifert.IndecomposableNoncyclic
      (FundamentalGroup (componentCarrier D.carrier D.components i).Carrier x) := by
  obtain ⟨δ, hδ, hδ1, hdisj⟩ := D.exists_width
  let P := D.decompositionPresentationOfWidth hδ hδ1 hdisj
  exact P.presentation.indecomposableNoncyclic_of_hyperbolic i
    (P.pieceBoundaryTori_incompressible hinj i) (P.presentation.card_ownedSide_pos hpos i) g hg x

end DifferentialGeometry.Topology.ThreeManifold
