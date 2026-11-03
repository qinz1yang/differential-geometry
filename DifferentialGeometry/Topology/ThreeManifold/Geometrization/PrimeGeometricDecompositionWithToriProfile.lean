module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.PrimeGeometricDecompositionHyperbolic
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusDecompositionPresentation
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold

inductive PieceProfile (C : CompactCarrier.{u}) (D : C.Components) (i : Fin D.count)
  | hyperbolic (geometry : C.InteriorGeometry (D.piece i))
      (model_eq :
        letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior (D.piece i))
        letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior (D.piece i))
        geometry.model = .hyperbolic)
  | graph (presentation : RawGraphPresentation (componentCarrier C D i))

namespace PieceProfile

variable {C : CompactCarrier.{u}} {D : C.Components} {i : Fin D.count}

theorem toOr : PieceProfile C D i →
    (∃ g : C.InteriorGeometry (D.piece i),
      letI := Manifold.interiorChartedSpace C.model ∞ (M := C.pieceInterior (D.piece i))
      letI := Manifold.interiorIsManifold C.model ∞ (M := C.pieceInterior (D.piece i))
      g.model = .hyperbolic) ∨
      Nonempty (RawGraphPresentation (componentCarrier C D i))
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
        Nonempty (RawGraphPresentation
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
