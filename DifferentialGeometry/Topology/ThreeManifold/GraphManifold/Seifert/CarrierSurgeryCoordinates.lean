module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
public import DifferentialGeometry.Topology.Manifold.InteriorCoordinates
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SeifertArithmetic
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Topology TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

private abbrev SurgeryE1 := EuclideanSpace ℝ (Fin 1)
abbrev SurgeryE2 := EuclideanSpace ℝ (Fin 2)
abbrev SurgeryE3 := EuclideanSpace ℝ (Fin 3)

private def surgeryTorusLinear : (SurgeryE1 × SurgeryE1) ≃L[ℝ] SurgeryE2 :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofFinrankEq _ _ (by simp))

private def surgerySignedLinear : ((SurgeryE1 × SurgeryE1) × ℝ) ≃L[ℝ] SurgeryE3 :=
  LinearEquiv.toContinuousLinearEquiv (LinearEquiv.ofFinrankEq _ _ (by simp))

theorem exists_surgerySignedCoordinates (p : Torus × ℝ) :
    ∃ d : PartialDiffeomorph signedCollarModel (𝓡 3) (Torus × ℝ) SurgeryE3 ∞,
      p ∈ d.source := by
  let a := PartialDiffeomorph.extendedChart (I := signedCollarModel) p
  let d := a.trans surgerySignedLinear.toDiffeomorph.toPartialDiffeomorph
  exact ⟨d, mem_extChartAt_source p, mem_univ _⟩

theorem exists_surgeryTorusCoordinates (t : Torus) :
    ∃ d : PartialDiffeomorph torusModel (𝓡 2) Torus SurgeryE2 ∞, t ∈ d.source := by
  let a := PartialDiffeomorph.extendedChart (I := torusModel) t
  let d := a.trans surgeryTorusLinear.toDiffeomorph.toPartialDiffeomorph
  exact ⟨d, mem_extChartAt_source t, mem_univ _⟩

theorem exists_surgeryInteriorCoordinates (C : CompactCarrier.{u}) {x : C.Carrier}
    (hx : x ∈ C.interior) :
    ∃ d : PartialDiffeomorph C.model (𝓡 3) C.Carrier SurgeryE3 ∞, x ∈ d.source := by
  obtain ⟨d, hd, hsource, hforward, hbackward⟩ := exists_interior_coordinates hx
  exact ⟨d, hd⟩

private def surgeryHalfProductDiffeomorph :
    (SurgeryE2 × EuclideanHalfSpace 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯
      EuclideanHalfSpace 3 := by
  let e := DifferentialGeometry.Manifold.modelLinearHomeomorphDiffeomorph
    ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3)
    DifferentialGeometry.Manifold.euclideanHalfSpaceProdHomeomorph
    DifferentialGeometry.Manifold.euclideanHalfSpaceProdCoordinates
    DifferentialGeometry.Manifold.euclideanHalfSpaceProdHomeomorph_model
  refine { e.toEquiv with contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · rw [chartedSpaceSelf_prod]
    exact e.contMDiff
  · rw [chartedSpaceSelf_prod]
    exact e.symm.contMDiff

theorem exists_surgeryHalfCollarCoordinates (p : Torus × EuclideanHalfSpace 1) :
    ∃ d : PartialDiffeomorph halfCollarModel (𝓡∂ 3)
      (Torus × EuclideanHalfSpace 1) (EuclideanHalfSpace 3) ∞, p ∈ d.source := by
  obtain ⟨a, ha⟩ := exists_surgeryTorusCoordinates p.1
  let d := (DifferentialGeometry.Topology.PartialDiffeomorph.prod a
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).toPartialDiffeomorph).trans
      surgeryHalfProductDiffeomorph.toPartialDiffeomorph
  exact ⟨d, ⟨ha, mem_univ _⟩, mem_univ _⟩

section HalfCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_surgeryHalfCoordinates_of_euclidean
    (d : PartialDiffeomorph I (𝓡 3) M SurgeryE3 ∞) {x : M} (hx : x ∈ d.source) :
    ∃ e : PartialDiffeomorph I (𝓡∂ 3) M (EuclideanHalfSpace 3) ∞, x ∈ e.source := by
  exact DifferentialGeometry.Topology.Manifold.exists_halfSpaceCoordinates_of_euclidean d hx

end HalfCoordinates

end DifferentialGeometry.Topology.ThreeManifold.Seifert
