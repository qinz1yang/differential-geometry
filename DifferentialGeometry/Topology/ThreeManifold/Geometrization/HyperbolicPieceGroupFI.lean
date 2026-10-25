import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCusps
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.HyperbolicPieceGroup
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionZeroCut
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import DifferentialGeometry.Topology.Manifold.Boundary.Collar

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Set Topology
open DifferentialGeometry.Topology (componentCarrier TorusDecomposition)
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (G : TorusPresentation W) (i : Fin G.components.count)

theorem isOpenEmbedding_collarChart (m : Fin (Fintype.card (G.OwnedSide i))) :
    IsOpenEmbedding (G.collarChart i m) :=
  DifferentialGeometry.Topology.BoundaryTori.isOpenEmbedding_collarChart G i m

theorem disjoint_range_collarChart :
    Pairwise fun m m' : Fin (Fintype.card (G.OwnedSide i)) =>
      Disjoint (range (G.collarChart i m)) (range (G.collarChart i m')) :=
  DifferentialGeometry.Topology.BoundaryTori.disjoint_range_collarChart G i

theorem isClosed_collarChart_image_half (m : Fin (Fintype.card (G.OwnedSide i))) :
    IsClosed (G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarHalf) :=
  DifferentialGeometry.Topology.BoundaryTori.isClosed_collarChart_image_half G i m

theorem isCompact_collarChart_core :
    IsCompact (⋃ m, G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarOpenHalf)ᶜ :=
  DifferentialGeometry.Topology.BoundaryTori.isCompact_collarChart_core G i

theorem coord_pos_of_mem_pieceInterior (m : Fin (Fintype.card (G.OwnedSide i)))
    {q : Torus × EuclideanHalfSpace 1}
    (hq : ((G.pieceBoundaryTori i).collar m q).val ∈
      G.cutCarrier.pieceInterior (G.components.piece i)) : 0 < q.2.val 0 :=
  DifferentialGeometry.Topology.BoundaryTori.coord_pos_of_mem_pieceInterior G i m hq

theorem mem_range_collarChart_of_val (m : Fin (Fintype.card (G.OwnedSide i)))
    (y : G.cutCarrier.pieceInterior (G.components.piece i)) {q : Torus × EuclideanHalfSpace 1}
    (hq1 : q.2.val 0 < 1)
    (hy : (y : G.cutCarrier.Carrier) = ((G.pieceBoundaryTori i).collar m q).val) :
    ∃ h : Ioo (0 : ℝ) 1, (h : ℝ) = q.2.val 0 ∧ G.collarChart i m (q.1, h) = y :=
  DifferentialGeometry.Topology.BoundaryTori.mem_range_collarChart_of_val G i m y hq1 hy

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
      (DifferentialGeometry.Geometry.HyperbolicPiece.collarTorus (G.isOpenEmbedding_collarChart i m) s₀) (1, 1)) :=
    fun m => G.injective_interiorCollarTorus i (s := 1 / 4) (by norm_num) (by norm_num) hports m
      (1, 1)
  obtain ⟨y⟩ := (inferInstance : Nonempty (G.cutCarrier.pieceInterior (G.components.piece i)))
  exact G.indecomposableNoncyclic_piece_of_interior i hports hn y
    (DifferentialGeometry.Geometry.HyperbolicPiece.freelyIndecomposable_of_cuspCollars hp hsurj (G.collarChart i)
      (G.isOpenEmbedding_collarChart i) (G.disjoint_range_collarChart i)
      (G.isClosed_collarChart_image_half i) (G.isCompact_collarChart_core i) s₀ hinj y) x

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
