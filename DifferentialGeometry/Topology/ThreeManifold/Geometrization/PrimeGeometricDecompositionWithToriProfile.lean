module

public import DifferentialGeometry.Topology.Manifold.Boundary.Collar
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionHyperbolic
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

inductive PieceProfile (C : CompactCarrier.{u}) (D : C.Components) (i : Fin D.count)
  | hyperbolic (geometry : C.InteriorGeometry (D.piece i))
      (model_eq :
        letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior (D.piece i))
        letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior (D.piece i))
        geometry.model = .hyperbolic)
  | graph (presentation : Geometrization.GraphPresentation.RawGraphPresentation (componentCarrier C D i))

namespace PieceProfile

variable {C : CompactCarrier.{u}} {D : C.Components} {i : Fin D.count}

theorem toOr : PieceProfile C D i →
    (∃ g : C.InteriorGeometry (D.piece i),
      letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior (D.piece i))
      letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior (D.piece i))
      g.model = .hyperbolic) ∨
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (componentCarrier C D i))
  | .hyperbolic g hg => Or.inl ⟨g, hg⟩
  | .graph G => Or.inr ⟨G⟩

theorem exists_hyperbolic_of_forall_ne_graph (p : PieceProfile C D i)
    (h : ∀ G, p ≠ .graph G) :
    ∃ g : C.InteriorGeometry (D.piece i),
      letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior (D.piece i))
      letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior (D.piece i))
      g.model = .hyperbolic := by
  cases p with
  | hyperbolic g hg => exact ⟨g, hg⟩
  | graph G => exact absurd rfl (h G)

end PieceProfile

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.TorusDecomposition

variable {M : ConnectedClosedOrientedManifold.{u} 3} {D : TorusDecomposition M}

theorem DecompositionPresentation.seamTorus_eq (P : DecompositionPresentation D)
    (j : Fin D.boundary.count) :
    P.presentation.seamTorus (P.seamIndex j) =
      D.reconstructionAtlas.torusInPrime D.reconstruction j := by
  ext t
  exact P.seam_zero_eq j t

theorem DecompositionPresentation.injective_seamTorus (P : DecompositionPresentation D)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (k : Fin P.presentation.pairing.count) (t₀ : Torus) :
    Function.Injective (FundamentalGroup.map (P.presentation.seamTorus k) t₀) := by
  obtain ⟨j, rfl⟩ := P.seamIndex.surjective k
  rw [P.seamTorus_eq j]
  exact hinj j t₀

end DifferentialGeometry.Topology.TorusDecomposition

namespace DifferentialGeometry.Topology.ThreeManifold

theorem exists_initialStageInputs (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M)
    (hinj : D.reconstructionAtlas.Incompressible D.reconstruction)
    (pieces : ∀ i : Fin D.components.count, PieceProfile D.carrier D.components i) :
    ∃ P : TorusDecomposition.DecompositionPresentation D,
      (∀ k t₀, Function.Injective (FundamentalGroup.map (P.presentation.seamTorus k) t₀)) ∧
      (∀ i, (P.presentation.pieceBoundaryTori i).incompressible) ∧
      ∀ i, (∃ g : (componentCarrier P.presentation.cutCarrier P.presentation.components i
          ).InteriorGeometry ⊤,
        letI := Manifold.interiorChartedSpace
          (componentCarrier P.presentation.cutCarrier P.presentation.components i).model ∞
          (M := (componentCarrier P.presentation.cutCarrier P.presentation.components i
            ).pieceInterior ⊤)
        letI := Manifold.interiorIsManifold
          (componentCarrier P.presentation.cutCarrier P.presentation.components i).model ∞
          (M := (componentCarrier P.presentation.cutCarrier P.presentation.components i
            ).pieceInterior ⊤)
        g.model = .hyperbolic) ∨
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation
          (componentCarrier P.presentation.cutCarrier P.presentation.components i)) := by
  obtain ⟨δ, hδ, hδ1, hdisj⟩ := D.exists_width
  refine ⟨D.decompositionPresentationOfWidth hδ hδ1 hdisj,
    (D.decompositionPresentationOfWidth hδ hδ1 hdisj).injective_seamTorus hinj,
    (D.decompositionPresentationOfWidth hδ hδ1 hdisj).pieceBoundaryTori_incompressible hinj,
    fun i => ?_⟩
  cases pieces i with
  | hyperbolic g hg =>
    exact Or.inl ⟨D.componentGeometry i g, (D.componentGeometry_model i g).trans hg⟩
  | graph G => exact Or.inr ⟨G⟩

end DifferentialGeometry.Topology.ThreeManifold

section HyperbolicPieceGroupFI

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Set Topology
open DifferentialGeometry.Topology (componentCarrier TorusDecomposition)
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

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
  obtain ⟨p, hp, hsurj, -⟩ := DifferentialGeometry.Geometry.Thurston.exists_isCoveringMap_of_hyperbolic' g hg
  have : Nonempty (Fin (Fintype.card (G.OwnedSide i))) := ⟨⟨0, hn⟩⟩
  let s₀ : Ioo (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  have hinj : ∀ m, Function.Injective (FundamentalGroup.map
      (DifferentialGeometry.Geometry.Thurston.collarTorus (DifferentialGeometry.Topology.Manifold.Boundary.isOpenEmbedding_collarChart G i m) s₀) (1, 1)) :=
    fun m => G.injective_interiorCollarTorus i (s := 1 / 4) (by norm_num) (by norm_num) hports m
      (1, 1)
  obtain ⟨y⟩ := (inferInstance : Nonempty (G.cutCarrier.pieceInterior (G.components.piece i)))
  exact G.indecomposableNoncyclic_piece_of_interior i hports hn y
    (DifferentialGeometry.Geometry.Thurston.freelyIndecomposable_of_cuspCollars hp hsurj (G.collarChart i)
      (DifferentialGeometry.Topology.Manifold.Boundary.isOpenEmbedding_collarChart G i) (DifferentialGeometry.Topology.Manifold.Boundary.disjoint_range_collarChart G i)
      (DifferentialGeometry.Topology.Manifold.Boundary.isClosed_collarChart_image_half G i) (DifferentialGeometry.Topology.Manifold.Boundary.isCompact_collarChart_core G i) s₀ hinj y) x

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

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
    DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.IndecomposableNoncyclic
      (FundamentalGroup (componentCarrier D.carrier D.components i).Carrier x) := by
  obtain ⟨δ, hδ, hδ1, hdisj⟩ := D.exists_width
  let P := D.decompositionPresentationOfWidth hδ hδ1 hdisj
  exact P.presentation.indecomposableNoncyclic_of_hyperbolic i
    (P.pieceBoundaryTori_incompressible hinj i) (P.presentation.card_ownedSide_pos hpos i) g hg x

end DifferentialGeometry.Topology.ThreeManifold

end

end HyperbolicPieceGroupFI
