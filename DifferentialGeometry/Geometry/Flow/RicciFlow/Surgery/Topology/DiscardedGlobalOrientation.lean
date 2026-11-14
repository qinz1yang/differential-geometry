module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedMapOrientation
public import DifferentialGeometry.Topology.Manifold.OrientationDiffeomorphTransport
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section
open Set Manifold Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem isClosed_diffeomorph_orientation_locus
    {M Y : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [TopologicalSpace Y] [ChartedSpace ThreeSpace Y]
    [IsManifold ThreeModel ∞ Y]
    (e : Diffeomorph ThreeModel ThreeModel M Y ∞)
    (oM : TangentOrientationSection M) (oY : TangentOrientationSection Y) :
    IsClosed {x : M | Orientation.map (Fin 3)
      (e.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
      oY.orientation (e x)} :=
  DifferentialGeometry.Topology.Manifold.isClosed_setOf_preservesOrientation e
    ⟨by simp [ThreeSpace], oM.orientation, oM.locally_constant⟩
    ⟨by simp [ThreeSpace], oY.orientation, oY.locally_constant⟩

namespace SmoothCutCapTransition

universe u

variable {P Q D N : OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace ThreeSpace Y] [IsManifold ThreeModel ∞ Y]
  (oY : TangentOrientationSection Y)
  [hCompact : CompactSpace {x : E.trace.tubes.core // x ∉ E.trace.retainedCore}]
  (fCore : C({x : E.trace.tubes.core // x ∉ E.trace.retainedCore}, Y))
  (fCap : (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) → C(Topology.Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) (s : Sphere 2),
    fCap b (Topology.Manifold.sphereToThreeBall s) = fCore
      ⟨E.trace.tubes.coreBoundarySphere b.1 (E.trace.capping.attaching b.1 s),
        E.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩)

include hCompact in
theorem discardedDesc_preservesTangentOrientation_of_piece_orientations
    (e : Diffeomorph ThreeModel ThreeModel D.Carrier Y ∞)
    (heq : (e : D.Carrier → Y) = E.trace.discardedDesc fCore fCap hboundary)
    (hcore : letI : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
        E.coreOpensCharts E.trace.discardedCoreOpen
      ∀ x : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore}, (𝓡∂ 3).IsInteriorPoint x →
        ContMDiffAt (𝓡∂ 3) ThreeModel ∞ fCore x ∧
        ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) ThreeModel
            (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x),
        ∃ hk : Function.Bijective (mfderiv (𝓡∂ 3) ThreeModel fCore x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
              (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel fCore x).toLinearMap hk))
            (P.orientation.orientation x.val.val) = oY.orientation (fCore x))
    (hcap : letI : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
      ∀ (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) (x : Topology.Manifold.ThreeBall),
        (𝓡∂ 3).IsInteriorPoint x → ContMDiffAt (𝓡∂ 3) ThreeModel ∞ (fCap b) x ∧
        ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) ThreeModel (Subtype.val : Topology.Manifold.ThreeBall → ThreeSpace) x),
        ∃ hk : Function.Bijective (mfderiv (𝓡∂ 3) ThreeModel (fCap b) x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel
              (Subtype.val : Topology.Manifold.ThreeBall → ThreeSpace) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) ThreeModel (fCap b) x).toLinearMap hk))
            ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
              (if b.1.2 then (1 : ℝˣ) else -1) • oY.orientation (fCap b x)) :
    PreservesTangentOrientation D.orientation oY (E.trace.discardedDesc fCore fCap hboundary) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.trace.tubes.core := E.coreCharts
  let : IsManifold (𝓡∂ 3) ∞ E.trace.tubes.core := E.coreSmooth
  let : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
    E.coreOpensCharts E.trace.discardedCoreOpen
  let : IsManifold (𝓡∂ 3) ∞ {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
    inferInstanceAs (IsManifold (𝓡∂ 3) ∞ E.trace.discardedCoreOpen)
  let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
  let : IsManifold (𝓡∂ 3) ∞ Topology.Manifold.ThreeBall := E.ballSmooth
  let A : Set D.Carrier := {y | Orientation.map (Fin 3)
    (e.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv (D.orientation.orientation y) =
      oY.orientation (e y)}
  let OM : DifferentialGeometry.ManifoldOrientation ThreeModel D.Carrier 3 :=
    ⟨by simp [ThreeSpace], D.orientation.orientation, D.orientation.locally_constant⟩
  let OY : DifferentialGeometry.ManifoldOrientation ThreeModel Y 3 :=
    ⟨by simp [ThreeSpace], oY.orientation, oY.locally_constant⟩
  have hfrom (y : D.Carrier)
      (hp : ∃ hf : Function.Bijective (mfderiv ThreeModel ThreeModel
        (E.trace.discardedDesc fCore fCap hboundary) y),
        PreservesTangentOrientationAt D.orientation oY (E.trace.discardedDesc fCore fCap hboundary) y hf) :
      y ∈ A := by
    obtain ⟨hf, hp⟩ := hp
    have hlin : (e.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv =
        LinearEquiv.ofBijective
          (mfderiv ThreeModel ThreeModel (E.trace.discardedDesc fCore fCap hboundary) y).toLinearMap hf := by
      apply LinearEquiv.ext
      intro v
      change mfderiv ThreeModel ThreeModel (e : D.Carrier → Y) y v = _
      rw [heq]
      rfl
    change Orientation.map (Fin 3) _ _ = _
    rw [hlin]
    have hvalue := congrFun heq y
    erw [hvalue]
    exact hp
  have hcoreImage : E.trace.discardedCoreInclusion ''
      (𝓡∂ 3).interior {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} ⊆ A := by
    rintro y ⟨z, hz, rfl⟩
    exact hfrom _ (E.discardedDesc_preservesTangentOrientationAt_core oY fCore fCap hboundary
      z hz (hcore z hz).1 (hcore z hz).2)
  have hcapImage (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) :
      E.trace.discardedCap b.1 b.2 '' (𝓡∂ 3).interior Topology.Manifold.ThreeBall ⊆ A := by
    rintro y ⟨z, hz, rfl⟩
    exact hfrom _ (E.discardedDesc_preservesTangentOrientationAt_cap oY fCore fCap hboundary
      b z hz (hcap b z hz).1 (hcap b z hz).2)
  have hcoreSubset : range E.trace.discardedCoreInclusion ⊆ closure A :=
    (E.trace.discardedCoreInclusion.continuous.range_subset_closure_image_dense
      (ModelWithCorners.dense_interior (𝓡∂ 3))).trans (closure_mono hcoreImage)
  have hcapSubset (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) :
      range (E.trace.discardedCap b.1 b.2) ⊆ closure A :=
    ((E.trace.discardedCap b.1 b.2).continuous.range_subset_closure_image_dense
      (ModelWithCorners.dense_interior (𝓡∂ 3))).trans (closure_mono (hcapImage b))
  have hdense : Dense A := by
    intro y
    have hy : y ∈ range E.trace.discardedCoreInclusion ∪
        ⋃ b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}, range (E.trace.discardedCap b.1 b.2) := by
      rw [E.trace.discardedCoreInclusion_union_discardedCaps]
      exact mem_univ _
    rcases hy with hy | hy
    · exact hcoreSubset hy
    · obtain ⟨b, hyb⟩ := mem_iUnion.mp hy
      exact hcapSubset b hyb
  have hpres : e.preservesOrientation OM OY :=
    Diffeomorph.preservesOrientation_of_dense e OM OY hdense
  rw [← heq]
  refine ⟨e.contMDiff, fun y => ⟨(e.mfderivToContinuousLinearEquiv (by simp) y).bijective, ?_⟩⟩
  have hlin : LinearEquiv.ofBijective (mfderiv ThreeModel ThreeModel (e : D.Carrier → Y) y).toLinearMap
      (e.mfderivToContinuousLinearEquiv (by simp) y).bijective =
      (e.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    rfl
  unfold PreservesTangentOrientationAt
  rw [hlin]
  exact hpres y

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
