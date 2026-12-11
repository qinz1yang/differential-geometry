module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Metric.Pullback.CrossSymmetry
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Sectional
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveLatePieceGeometry

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Collapse
universe u

def cutPieceMap {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count) :
    (D.component i).Carrier → M.Carrier :=
  fun x => D.reconstruction.val (D.boundary.quotientMap x.val)

def isInducedCutMetric {M : ConnectedClosedOrientedManifold.{u} 3}
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier) : Prop :=
  ∀ (x : (D.component i).Carrier) (v w : TangentSpace (D.component i).model x),
    h.inner x v w = g.inner (cutPieceMap D i x)
      (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) x v)
      (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) x w)

inductive HyperbolicOrCollapsed {M : ConnectedClosedOrientedManifold.{u} 3}
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (K : ℕ) (A : ℝ → ℝ) (w₀ : ℝ)
    (i : Fin D.components.count)
  | hyperbolic (geometry : D.carrier.InteriorGeometry (D.components.piece i))
      (model_eq : isHyperbolicInteriorGeometry geometry)
  | collapsed
      (metric : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
      (induced : isInducedCutMetric g D i metric)
      (hypotheses : staticCollapseHypotheses (D.component i) metric K A w₀)
  | nonnegative
      (metric : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
      (induced : isInducedCutMetric g D i metric)
      (closed : (D.component i).model.boundary (D.component i).Carrier = ∅)
      (curvature : DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow metric 0)

end DifferentialGeometry.Geometry.Collapse

end MoveLatePieceGeometry

section MoveClosedCutComponent

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

section CutPiece

variable {M : ConnectedClosedOrientedManifold.{u} 3}

theorem mem_interior_of_closed_cut_component (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (x : D.components.piece i) : x.val ∈ D.carrier.interior := by
  have hxb : x ∉ D.carrier.model.boundary (D.components.piece i) := by
    intro hx
    have hx' : x ∈ (D.component i).model.boundary (D.component i).Carrier := hx
    rw [hclosed] at hx'
    exact hx'
  have hxi : D.carrier.model.IsInteriorPoint x := by
    rcases D.carrier.model.isInteriorPoint_or_isBoundaryPoint x with h | h
    · exact h
    · exact (hxb h).elim
  exact D.carrier.model.isInteriorPoint_iff_isInteriorPoint_val.mp hxi

theorem cutPieceMap_eq_interiorDiffeomorph (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (x : D.components.piece i) :
    cutPieceMap D i x =
      D.reconstruction.val
        (D.reconstructionAtlas.interiorDiffeomorph
          ⟨x.val, mem_interior_of_closed_cut_component D i hclosed x⟩).val := by
  rw [D.reconstructionAtlas.interior_map]
  rfl

theorem isLocalDiffeomorph_cutPieceMap_of_closed (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅) :
    IsLocalDiffeomorph (D.component i).model (𝓡 3) ∞ (cutPieceMap D i) := by
  let := D.reconstructionAtlas.charts
  have hint := mem_interior_of_closed_cut_component D i hclosed
  have hι : IsLocalDiffeomorph D.carrier.model D.carrier.model ∞
      (fun x : D.components.piece i => (⟨x.val, hint x⟩ : D.carrier.interior)) := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict (V := D.carrier.interior) (f := Subtype.val) hint
      (isLocalDiffeomorph_subtype_val (I := D.carrier.model) (D.components.piece i) x)
  have hΦ := D.reconstructionAtlas.interiorDiffeomorph.isLocalDiffeomorph
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Subtype.val : D.reconstructionAtlas.interiorImage → D.boundary.Assembled) :=
    isLocalDiffeomorph_subtype_val _
  have hr := D.reconstruction.val.isLocalDiffeomorph
  have hcomp := isLocalDiffeomorph_comp hr
    (isLocalDiffeomorph_comp hval (isLocalDiffeomorph_comp hΦ hι))
  have heq : (⇑D.reconstruction.val ∘ Subtype.val ∘ ⇑D.reconstructionAtlas.interiorDiffeomorph ∘
      fun x : D.components.piece i => (⟨x.val, hint x⟩ : D.carrier.interior)) =
        cutPieceMap D i := by
    funext x
    exact (cutPieceMap_eq_interiorDiffeomorph D i hclosed x).symm
  rw [← heq]
  exact hcomp

theorem injective_cutPieceMap_of_closed (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅) :
    Function.Injective (cutPieceMap D i) := by
  intro x y hxy
  rw [cutPieceMap_eq_interiorDiffeomorph D i hclosed x,
    cutPieceMap_eq_interiorDiffeomorph D i hclosed y] at hxy
  have h1 := D.reconstruction.val.injective hxy
  have h2 := D.reconstructionAtlas.interiorDiffeomorph.injective (Subtype.ext h1)
  have h3 : x.val = y.val := congrArg (fun z : D.carrier.interior => z.val) h2
  exact Subtype.ext h3

theorem surjective_cutPieceMap_of_closed (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅) :
    Function.Surjective (cutPieceMap D i) := by
  have hf := isLocalDiffeomorph_cutPieceMap_of_closed D i hclosed
  have : ConnectedSpace (D.components.piece i) := D.components.connected i
  have hc : IsClopen (Set.range (cutPieceMap D i)) :=
    ⟨(isCompact_range hf.contMDiff.continuous).isClosed, hf.isOpen_range⟩
  rcases isClopen_iff.mp hc with he | hu
  · obtain ⟨x⟩ := (inferInstance : Nonempty (D.components.piece i))
    have hx : cutPieceMap D i x ∈ Set.range (cutPieceMap D i) := Set.mem_range_self x
    rw [he] at hx
    exact hx.elim
  · exact Set.range_eq_univ.mp hu

theorem exists_diffeomorph_of_closed_cut_component (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅) :
    ∃ e : Diffeomorph (D.component i).model (𝓡 3) (D.component i).Carrier M.Carrier ∞,
      ∀ x, e x = cutPieceMap D i x :=
  ⟨(isLocalDiffeomorph_cutPieceMap_of_closed D i hclosed).diffeomorphOfBijective
      ⟨injective_cutPieceMap_of_closed D i hclosed, surjective_cutPieceMap_of_closed D i hclosed⟩,
    fun _ => rfl⟩

theorem exists_sectionalBoundedBelow_isInducedCutMetric_of_closed_cut_component
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier) {K : ℝ}
    (hsec : Comparison.SectionalBoundedBelow h K) :
    ∃ g' : SmoothRiemannianMetric (𝓡 3) M.Carrier,
      Comparison.SectionalBoundedBelow g' K ∧ isInducedCutMetric g' D i h := by
  obtain ⟨e, he⟩ := exists_diffeomorph_of_closed_cut_component M D i hclosed
  have hfun : (⇑e : (D.component i).Carrier → M.Carrier) = cutPieceMap D i := funext he
  refine ⟨DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e.symm,
    DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.sectionalBoundedBelow_pullbackMetricCross h e.symm hsec, ?_⟩
  intro x v w
  have hback := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_pullbackMetricCross_symm h e
  calc h.inner x v w
      = (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e.symm) e).inner x v w := by
        rw [hback]
    _ = _ := by
        rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hfun]

theorem exists_sectional_nonneg_of_closed_cut_component (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hsec : DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow h 0) :
    ∃ g' : SmoothRiemannianMetric (𝓡 3) M.Carrier,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0 := by
  obtain ⟨g', hg', -⟩ :=
    exists_sectionalBoundedBelow_isInducedCutMetric_of_closed_cut_component M D i hclosed h hsec
  exact ⟨g', hg'⟩

theorem sectionalBoundedBelow_of_isInducedCutMetric_of_closed
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (hclosed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {K : ℝ}
    (hsec : Comparison.SectionalBoundedBelow h K) :
    Comparison.SectionalBoundedBelow g K := by
  obtain ⟨e, he⟩ := exists_diffeomorph_of_closed_cut_component M D i hclosed
  have hfun : (⇑e : (D.component i).Carrier → M.Carrier) = cutPieceMap D i := funext he
  have hh : h = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hfun]
    exact hind x v w
  have hg : g = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h e.symm := by
    rw [hh]
    exact (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_pullbackMetricCross_symm g e.symm).symm
  rw [hg]
  exact DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.sectionalBoundedBelow_pullbackMetricCross h e.symm hsec

theorem sectionalBoundedBelow_zero_of_nonnegative_cut_piece
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (metric : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (induced : isInducedCutMetric g D i metric)
    (closed : (D.component i).model.boundary (D.component i).Carrier = ∅)
    (curvature : Comparison.SectionalBoundedBelow metric 0) :
    Comparison.SectionalBoundedBelow g 0 ∧
      ∃ e : Diffeomorph (D.component i).model (𝓡 3) (D.component i).Carrier M.Carrier ∞,
        ∀ x, e x = cutPieceMap D i x := by
  exact ⟨sectionalBoundedBelow_of_isInducedCutMetric_of_closed g D i closed metric induced
    curvature, exists_diffeomorph_of_closed_cut_component M D i closed⟩

end CutPiece

end DifferentialGeometry.Geometry.Collapse

end MoveClosedCutComponent

end
