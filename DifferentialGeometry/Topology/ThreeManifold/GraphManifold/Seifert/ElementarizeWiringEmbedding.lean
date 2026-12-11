module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Manifold.Immersion
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Atlas
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BaseMorse
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.PUnit
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.PUnit
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Convex.Contractible
import all Mathlib.Analysis.LocallyConvex.SeparatingDual
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.DiscreteUniformity

public section

set_option autoImplicit false

noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

section Core

variable {B : Geometrization.GraphPresentation.CompactSurface.{u}} (D : BaseMorseData B)

theorem isImmersionAtOfComplement_ambientChart_val (y : D.core.Carrier) :
    IsImmersionAtOfComplement PUnit.{1} (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun z : D.core.Carrier => D.coreAtlas.ambientChart y z.val) y := by
  set C := D.coreAtlas
  refine IsImmersionAtOfComplement.mk_of_charts
    (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 2)) PUnit.{1})
    (C.chart y) (OpenPartialHomeomorph.refl _) (C.mem_source y) (mem_univ _)
    (IsManifold.chart_mem_maximalAtlas y)
    (IsManifold.chart_mem_maximalAtlas (0 : EuclideanSpace ℝ (Fin 2)))
    (fun _ _ => mem_univ _) ?_
  intro u hu
  let z := ((C.chart y).extend (𝓡∂ 2)).symm u
  have hz : z ∈ (C.chart y).source := by
    simpa only [OpenPartialHomeomorph.extend_source] using
      ((C.chart y).extend (𝓡∂ 2)).map_target hu
  have h1 := OpenPartialHomeomorph.restrictSubtypes_apply
    (C.ambientChart y).toOpenPartialHomeomorph _ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} y
    (0 : EuclideanHalfSpace 2) (C.mem_iff y) z hz
  have h2 : ((C.chart y).extend (𝓡∂ 2)) z = u := ((C.chart y).extend (𝓡∂ 2)).right_inv hu
  change C.ambientChart y z.val = u
  exact h1.symm.trans h2

theorem isInteriorPoint_core_val (y : D.core.Carrier) :
    (Geometrization.GraphPresentation.SurfaceModel.model B.kind).IsInteriorPoint y.val :=
  D.isInteriorPoint_of_pos (D.level_zero_pos.trans_le y.2)

theorem exists_translation_surfaceModel (k : Geometrization.GraphPresentation.SurfaceModel) :
    ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧
      ∀ u, u ∈ range (Geometrization.GraphPresentation.SurfaceModel.model k) ↔ u + v ∈ range (Geometrization.GraphPresentation.SurfaceModel.model k) := by
  cases k with
  | closed =>
    refine ⟨EuclideanSpace.single 0 1, ?_, fun u => ?_⟩
    · intro h
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
      simp at this
    · simp
  | withBoundary =>
    refine ⟨EuclideanSpace.single 1 1, ?_, fun u => ?_⟩
    · intro h
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
      simp at this
    · change u ∈ range (𝓡∂ 2) ↔ u + EuclideanSpace.single 1 1 ∈ range (𝓡∂ 2)
      rw [range_modelWithCornersEuclideanHalfSpace]
      simp

theorem isSmoothEmbedding_val_comp_of_core {k : Geometrization.GraphPresentation.SurfaceModel} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Geometrization.GraphPresentation.SurfaceModel.Space k) X] [IsManifold (Geometrization.GraphPresentation.SurfaceModel.model k) ∞ X]
    {g : X → D.core.Carrier}
    (hg : IsSmoothEmbedding (Geometrization.GraphPresentation.SurfaceModel.model k) (Geometrization.GraphPresentation.SurfaceModel.model D.core.kind) ∞ g) :
    IsSmoothEmbedding (Geometrization.GraphPresentation.SurfaceModel.model k) (Geometrization.GraphPresentation.SurfaceModel.model B.kind) ∞
      (fun x => (g x).val) := by
  refine ⟨?_, Topology.IsEmbedding.subtypeVal.comp hg.isEmbedding⟩
  obtain ⟨F, _hFadd, _hFspace, hF⟩ := hg.isImmersion
  have hcont : Continuous fun x => (g x).val :=
    continuous_subtype_val.comp hg.isEmbedding.continuous
  refine IsImmersionOfComplement.isImmersion (F := F × PUnit.{1}) fun x => ?_
  have hFc : CompleteSpace F := completeSpace_of_continuousLinearEquiv_prod (hF x).equiv
  have hval := isImmersionAtOfComplement_ambientChart_val D (g x)
  have hxA : (g x).val ∈ (D.coreAtlas.ambientChart (g x)).source := D.coreAtlas.mem_source (g x)
  have hv := exists_translation_surfaceModel k
  refine Manifold.IsImmersionAtOfComplement.of_ambient_chart hcont
    (D.coreAtlas.ambientChart (g x)) hxA ?_ hv
  cases k with
  | closed =>
    exact IsImmersionAtOfComplement.comp_of_isInteriorPoint (f := g)
      (g := fun z : D.core.Carrier => D.coreAtlas.ambientChart (g x) z.val) (hF x) hval (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 2))
  | withBoundary =>
    exact IsImmersionAtOfComplement.comp_of_smoothBoundary (f := g)
      (g := fun z : D.core.Carrier => D.coreAtlas.ambientChart (g x) z.val) (hF x) hval

end Core

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
