module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapInterior
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedCapMaps
public import DifferentialGeometry.Topology.Manifold.OrientationDiffeomorphTransport
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Ray
import all Mathlib.Order.Notation

public section

noncomputable section
open Set Manifold Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem isClosed_diffeomorph_orientation_locus
    {M Y : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [TopologicalSpace Y] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Y]
    (e : Diffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel M Y ∞)
    (oM : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (oY : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection Y) :
    IsClosed {x : M | Orientation.map (Fin 3)
      (e.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv (oM.orientation x) =
      oY.orientation (e x)} :=
  DifferentialGeometry.Topology.Manifold.isClosed_setOf_preservesOrientation e
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace], oM.orientation, oM.locally_constant⟩
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace], oY.orientation, oY.locally_constant⟩

namespace SmoothCutCapTransition

universe u

variable {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (E : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.discardedCap_positive (b : E.trace.tubes.Boundary) (hb : E.trace.capDiscarded b) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
    ∀ x : Topology.Manifold.ThreeBall, (𝓡∂ 3).IsInteriorPoint x →
      ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x),
      ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.discardedCap b hb) x),
        Orientation.map (Fin 3)
          ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x).toLinearMap hi).symm.trans
            (LinearEquiv.ofBijective
              (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.discardedCap b hb) x).toLinearMap hj))
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
            (if b.2 then (1 : ℝˣ) else -1) • D.orientation.orientation (E.trace.discardedCap b hb x) := by
  let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
  intro x hx
  obtain ⟨hi, hk, hcap⟩ := E.cap_positive b x hx
  obtain ⟨hp, hpres⟩ := E.presentation_positive (E.trace.capping.cap b x)
  have hj : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.discardedCap b hb) x) :=
    DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
      (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.discardedCap b hb) x
      ((E.discardedCap_isSmoothEmbedding b hb).isImmersion.isImmersionAt x)
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  have hcomp : (Sum.inr : D.Carrier → Q.Carrier ⊕ D.Carrier) ∘ E.trace.discardedCap b hb =
      E.presentation ∘ E.trace.capping.cap b := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, E.trace.inr_discardedCap, E.presentation_eq]
  have hd : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((Sum.inr : D.Carrier → Q.Carrier ⊕ D.Carrier) ∘ E.trace.discardedCap b hb) x :
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.presentation ∘ E.trace.capping.cap b) x := by rw [hcomp]
  rw [mfderiv_comp x ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _)
    ((E.discardedCap_contMDiff b hb).mdifferentiable (by simp) x), mfderiv_sumInr,
    mfderiv_comp x (E.presentation.contMDiff.mdifferentiable (by simp) _)
      ((E.cap_smooth b).contMDiff.mdifferentiable (by simp) x)] at hd
  let A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x).toLinearMap hi
  let B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.capping.cap b) x).toLinearMap hk
  let C : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.presentation (E.trace.capping.cap b x)).toLinearMap hp
  let J : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.discardedCap b hb) x).toLinearMap hj
  have hJ : J = B.trans C := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L v) hd
  have hcap' : Orientation.map (Fin 3) (A.symm.trans B)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      (if b.2 then (1 : ℝˣ) else -1) • N.orientation.orientation (E.trace.capping.cap b x) := hcap
  have hpres' : Orientation.map (Fin 3) C
      (N.orientation.orientation (E.trace.capping.cap b x)) =
      D.orientation.orientation (E.trace.discardedCap b hb x) := by
    have heq : E.presentation (E.trace.capping.cap b x) = Sum.inr (E.trace.discardedCap b hb x) := by
      rw [E.presentation_eq]
      exact (E.trace.inr_discardedCap b hb x).symm
    change Orientation.map (Fin 3) C
      (N.orientation.orientation (E.trace.capping.cap b x)) =
      (match E.presentation (E.trace.capping.cap b x) with
       | Sum.inl q => Q.orientation.orientation q
       | Sum.inr d => D.orientation.orientation d) at hpres
    rw [heq] at hpres
    exact hpres
  refine ⟨hi, hj, ?_⟩
  change Orientation.map (Fin 3) (A.symm.trans J) _ = _
  rw [hJ]
  change Orientation.map (Fin 3) ((A.symm.trans B).trans C) _ = _
  rw [← DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between, hcap']
  cases hside : b.2
  · simp only [Bool.false_eq_true, ite_false, Module.Ray.neg_units_smul, one_smul]
    exact (Orientation.map_neg C (N.orientation.orientation (E.trace.capping.cap b x))).trans
      (congrArg Neg.neg hpres')
  · simpa only [hside, ite_true, one_smul] using hpres'

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.discardedCoreInclusion_positive :
    letI : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
      E.coreOpensCharts E.trace.discardedCoreOpen
    ∀ x : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore}, (𝓡∂ 3).IsInteriorPoint x →
      ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x),
      ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.discardedCoreInclusion x),
        Orientation.map (Fin 3)
          ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x).toLinearMap hi).symm.trans
            (LinearEquiv.ofBijective
              (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.discardedCoreInclusion x).toLinearMap hj))
          (P.orientation.orientation x.val.val) =
            D.orientation.orientation (E.trace.discardedCoreInclusion x) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.trace.tubes.core := E.coreCharts
  let : IsManifold (𝓡∂ 3) ∞ E.trace.tubes.core := E.coreSmooth
  let : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
    E.coreOpensCharts E.trace.discardedCoreOpen
  intro x hx
  let U := E.trace.discardedCoreOpen
  have hxCore : (𝓡∂ 3).IsInteriorPoint x.val :=
    (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (I := 𝓡∂ 3) (u := U) (x := x)).mp hx
  obtain ⟨ha, hk, hcore⟩ := E.core_positive x.val hxCore
  obtain ⟨hp, hpres⟩ := E.presentation_positive (E.trace.capping.coreInclusion x.val)
  let a : U → P.Carrier := fun z => z.val.val
  let k : U → N.Carrier := fun z => E.trace.capping.coreInclusion z.val
  have ha' : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel a x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : E.trace.tubes.core → P.Carrier) x.val := by
    change mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((Subtype.val : E.trace.tubes.core → P.Carrier) ∘ (Subtype.val : U → E.trace.tubes.core)) x = _
    rw [mfderiv_comp x (E.core_induced.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (I := 𝓡∂ 3) (U := U) (n := ∞)).mdifferentiable (by simp) x),
      mfderiv_subtype_val]
    rfl
  have hk' : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel k x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.capping.coreInclusion x.val := by
    change mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (E.trace.capping.coreInclusion ∘ (Subtype.val : U → E.trace.tubes.core)) x = _
    rw [mfderiv_comp x (E.core_inclusion_smooth.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_subtype_val (I := 𝓡∂ 3) (U := U) (n := ∞)).mdifferentiable (by simp) x),
      mfderiv_subtype_val]
    rfl
  have hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel a x) := ha' ▸ ha
  have hj : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.discardedCoreInclusion x) :=
    DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
      (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.discardedCoreInclusion x
      (E.discardedCoreInclusion_isSmoothEmbedding.isImmersion.isImmersionAt x) (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  have hksmooth : ContMDiff (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ k :=
    E.core_inclusion_smooth.contMDiff.comp contMDiff_subtype_val
  have hcomp : (Sum.inr : D.Carrier → Q.Carrier ⊕ D.Carrier) ∘ E.trace.discardedCoreInclusion =
      E.presentation ∘ k := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, E.trace.inr_discardedCoreInclusion, E.presentation_eq]
  have hd : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((Sum.inr : D.Carrier → Q.Carrier ⊕ D.Carrier) ∘ E.trace.discardedCoreInclusion) x :
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.presentation ∘ k) x := by rw [hcomp]
  rw [mfderiv_comp x ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _)
    (E.discardedCoreInclusion_isSmoothEmbedding.contMDiff.mdifferentiable (by simp) x), mfderiv_sumInr,
    mfderiv_comp x (E.presentation.contMDiff.mdifferentiable (by simp) _) (hksmooth.mdifferentiable (by simp) x),
    hk'] at hd
  let A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : E.trace.tubes.core → P.Carrier) x.val).toLinearMap ha
  let B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.capping.coreInclusion x.val).toLinearMap hk
  let C : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.presentation (E.trace.capping.coreInclusion x.val)).toLinearMap hp
  let J : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.trace.discardedCoreInclusion x).toLinearMap hj
  have hA : LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel a x).toLinearMap hi = A := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L v) ha'
  have hJ : J = B.trans C := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun L : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => L v) hd
  have hcore' : Orientation.map (Fin 3) (A.symm.trans B) (P.orientation.orientation x.val.val) =
      N.orientation.orientation (E.trace.capping.coreInclusion x.val) := hcore
  have hpres' : Orientation.map (Fin 3) C (N.orientation.orientation (E.trace.capping.coreInclusion x.val)) =
      D.orientation.orientation (E.trace.discardedCoreInclusion x) := by
    have heq : E.presentation (E.trace.capping.coreInclusion x.val) = Sum.inr (E.trace.discardedCoreInclusion x) := by
      rw [E.presentation_eq]
      exact (E.trace.inr_discardedCoreInclusion x).symm
    change Orientation.map (Fin 3) C (N.orientation.orientation (E.trace.capping.coreInclusion x.val)) =
      (match E.presentation (E.trace.capping.coreInclusion x.val) with
       | Sum.inl q => Q.orientation.orientation q
       | Sum.inr d => D.orientation.orientation d) at hpres
    rw [heq] at hpres
    exact hpres
  refine ⟨hi, hj, ?_⟩
  change Orientation.map (Fin 3)
    ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel a x).toLinearMap hi).symm.trans J) _ = _
  rw [hA, hJ]
  change Orientation.map (Fin 3) ((A.symm.trans B).trans C) _ = _
  exact (DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between (A.symm.trans B) C
    (P.orientation.orientation x.val.val)).symm.trans
    ((congrArg (Orientation.map (Fin 3) C) hcore').trans hpres')

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Y] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Y]
  (oY : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection Y)
  [hCompact : CompactSpace {x : E.trace.tubes.core // x ∉ E.trace.retainedCore}]
  (fCore : C({x : E.trace.tubes.core // x ∉ E.trace.retainedCore}, Y))
  (fCap : (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) → C(Topology.Manifold.ThreeBall, Y))
  (hboundary : ∀ (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) (s : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2),
    fCap b (Topology.Manifold.sphereToThreeBall s) = fCore
      ⟨E.trace.tubes.coreBoundarySphere b.1 (E.trace.capping.attaching b.1 s),
        E.trace.capDiscarded_coreBoundarySphere_not_mem_retainedCore b.1 b.2 _⟩)

include hCompact in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.discardedDesc_preservesTangentOrientationAt_core :
    letI : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
      E.coreOpensCharts E.trace.discardedCoreOpen
    ∀ x : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore},
      (𝓡∂ 3).IsInteriorPoint x → ContMDiffAt (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fCore x →
      (∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x),
       ∃ hk : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore x),
        Orientation.map (Fin 3)
          ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x).toLinearMap hi).symm.trans
            (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore x).toLinearMap hk))
          (P.orientation.orientation x.val.val) = oY.orientation (fCore x)) →
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (E.trace.discardedDesc fCore fCap hboundary) (E.trace.discardedCoreInclusion x)),
        DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt D.orientation oY (E.trace.discardedDesc fCore fCap hboundary)
          (E.trace.discardedCoreInclusion x) hf := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.trace.tubes.core := E.coreCharts
  let : IsManifold (𝓡∂ 3) ∞ E.trace.tubes.core := E.coreSmooth
  let : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
    E.coreOpensCharts E.trace.discardedCoreOpen
  intro x hx hCore htarget
  obtain ⟨hi, hj, hsource⟩ := E.discardedCoreInclusion_positive x hx
  obtain ⟨hi', hk, htarget⟩ := htarget
  let f := E.trace.discardedDesc fCore fCap hboundary
  let j := E.trace.discardedCoreInclusion
  have hfAt : ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f (j x) :=
    E.discardedDesc_contMDiffAt_core_of_isInteriorPoint DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore fCap hboundary
      le_rfl x hx hCore
  have hjAt := E.discardedCoreInclusion_isSmoothEmbedding.contMDiff.contMDiffAt (x := x)
  have hcomp : (f : D.Carrier → Y) ∘ j = fCore :=
    funext (E.trace.discardedDesc_core fCore fCap hboundary)
  have hd : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((f : D.Carrier → Y) ∘ j) x :
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore x := by rw [hcomp]
  rw [mfderiv_comp x (hfAt.mdifferentiableAt (by simp)) (hjAt.mdifferentiableAt (by simp))] at hd
  let A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x).toLinearMap hi
  let J : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j x).toLinearMap hj
  let K : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore x).toLinearMap hk
  let L := J.symm.trans K
  have hdL : (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      L.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := J.surjective v
    have hv := congrArg (fun B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => B w) hd
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x) (J w) = K w at hv
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x) (J w) = K (J.symm (J w))
    rw [J.symm_apply_apply]
    exact hv
  have hbij : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)) := by
    rw [hdL]
    exact L.bijective
  have heq : LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)).toLinearMap hbij = L := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => B v) hdL
  have hlin : (A.symm.trans J).trans L = A.symm.trans K := by
    apply LinearEquiv.ext
    intro v
    exact congrArg K (J.symm_apply_apply (A.symm v))
  have hsource' : Orientation.map (Fin 3) (A.symm.trans J) (P.orientation.orientation x.val.val) =
      D.orientation.orientation (j x) := hsource
  have htarget' : Orientation.map (Fin 3) (A.symm.trans K) (P.orientation.orientation x.val.val) =
      oY.orientation (fCore x) := htarget
  refine ⟨hbij, ?_⟩
  unfold DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt
  change Orientation.map (Fin 3)
    (LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)).toLinearMap hbij)
      (D.orientation.orientation (j x)) = oY.orientation (f (j x))
  rw [heq]
  have hor := congrArg (Orientation.map (Fin 3) L) hsource'.symm
  have hm := DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between (A.symm.trans J) L
    (P.orientation.orientation x.val.val)
  have hres := hor.trans (hm.trans ((congrArg (fun B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
    Orientation.map (Fin 3) B (P.orientation.orientation x.val.val)) hlin).trans htarget'))
  have hvalue : f (j x) = fCore x := E.trace.discardedDesc_core fCore fCap hboundary x
  erw [hvalue]
  exact hres

include hCompact in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.discardedDesc_preservesTangentOrientationAt_cap (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) :
    letI : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
    ∀ x : Topology.Manifold.ThreeBall,
      (𝓡∂ 3).IsInteriorPoint x → ContMDiffAt (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fCap b) x →
      (∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x),
       ∃ hk : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fCap b) x),
        Orientation.map (Fin 3)
          ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x).toLinearMap hi).symm.trans
            (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fCap b) x).toLinearMap hk))
          ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) = (if b.1.2 then (1 : ℝˣ) else -1) • oY.orientation (fCap b x)) →
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          (E.trace.discardedDesc fCore fCap hboundary) (E.trace.discardedCap b.1 b.2 x)),
        DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt D.orientation oY (E.trace.discardedDesc fCore fCap hboundary)
          (E.trace.discardedCap b.1 b.2 x) hf := by
  let : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
  intro x hx hCore htarget
  obtain ⟨hi, hj, hsource⟩ := E.discardedCap_positive b.1 b.2 x hx
  obtain ⟨hi', hk, htarget⟩ := htarget
  let f := E.trace.discardedDesc fCore fCap hboundary
  let j := E.trace.discardedCap b.1 b.2
  have hfAt : ContMDiffAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f (j x) :=
    E.discardedDesc_contMDiffAt_cap_of_isInteriorPoint DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore fCap hboundary
      le_rfl b x hx hCore
  have hjAt := (E.discardedCap_isSmoothEmbedding b.1 b.2).contMDiff.contMDiffAt (x := x)
  have hcomp : (f : D.Carrier → Y) ∘ j = fCap b :=
    funext (E.trace.discardedDesc_cap fCore fCap hboundary b)
  have hd : (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((f : D.Carrier → Y) ∘ j) x :
      DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fCap b) x := by rw [hcomp]
  rw [mfderiv_comp x (hfAt.mdifferentiableAt (by simp)) (hjAt.mdifferentiableAt (by simp))] at hd
  let A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x).toLinearMap hi
  let J : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel j x).toLinearMap hj
  let K : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := LinearEquiv.ofBijective
    (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fCap b) x).toLinearMap hk
  let L := J.symm.trans K
  have hdL : (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      L.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := J.surjective v
    have hv := congrArg (fun B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => B w) hd
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x) (J w) = K w at hv
    change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x) (J w) = K (J.symm (J w))
    rw [J.symm_apply_apply]
    exact hv
  have hbij : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)) := by
    rw [hdL]
    exact L.bijective
  have heq : LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)).toLinearMap hbij = L := by
    apply LinearEquiv.ext
    intro v
    exact congrArg (fun B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => B v) hdL
  have hlin : (A.symm.trans J).trans L = A.symm.trans K := by
    apply LinearEquiv.ext
    intro v
    exact congrArg K (J.symm_apply_apply (A.symm v))
  have hsource' : Orientation.map (Fin 3) (A.symm.trans J) ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      (if b.1.2 then (1 : ℝˣ) else -1) • D.orientation.orientation (j x) := hsource
  have htarget' : Orientation.map (Fin 3) (A.symm.trans K) ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      (if b.1.2 then (1 : ℝˣ) else -1) • oY.orientation (fCap b x) := htarget
  refine ⟨hbij, ?_⟩
  unfold DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt
  change Orientation.map (Fin 3)
    (LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel f (j x)).toLinearMap hbij)
      (D.orientation.orientation (j x)) = oY.orientation (f (j x))
  rw [heq]
  have hor := congrArg (Orientation.map (Fin 3) L) hsource'.symm
  have hm := DifferentialGeometry.Topology.Orientation.VectorBundle.map_orientation_trans_between (A.symm.trans J) L
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
  have hres := hor.trans (hm.trans ((congrArg (fun B : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace =>
    Orientation.map (Fin 3) B ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)) hlin).trans htarget'))
  have hvalue : f (j x) = fCap b x := E.trace.discardedDesc_cap fCore fCap hboundary b x
  erw [hvalue]
  cases hside : b.1.2
  · simp only [hside, Bool.false_eq_true, ite_false, Module.Ray.neg_units_smul, one_smul] at hres
    have hn := (Orientation.map_neg L (D.orientation.orientation (j x))).symm.trans hres
    exact neg_injective hn
  · simp only [hside, ite_true, one_smul] at hres
    exact hres

include hCompact in
theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.discardedDesc_preservesTangentOrientation_of_piece_orientations
    (e : Diffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.Carrier Y ∞)
    (heq : (e : D.Carrier → Y) = E.trace.discardedDesc fCore fCap hboundary)
    (hcore : letI : ChartedSpace (EuclideanHalfSpace 3) {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} :=
        E.coreOpensCharts E.trace.discardedCoreOpen
      ∀ x : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore}, (𝓡∂ 3).IsInteriorPoint x →
        ContMDiffAt (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ fCore x ∧
        ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x),
        ∃ hk : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              (fun z : {x : E.trace.tubes.core // x ∉ E.trace.retainedCore} => (z.val : P.Carrier)) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel fCore x).toLinearMap hk))
            (P.orientation.orientation x.val.val) = oY.orientation (fCore x))
    (hcap : letI : ChartedSpace (EuclideanHalfSpace 3) Topology.Manifold.ThreeBall := E.ballCharts
      ∀ (b : {b : E.trace.tubes.Boundary // E.trace.capDiscarded b}) (x : Topology.Manifold.ThreeBall),
        (𝓡∂ 3).IsInteriorPoint x → ContMDiffAt (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fCap b) x ∧
        ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x),
        ∃ hk : Function.Bijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fCap b) x),
          Orientation.map (Fin 3)
            ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              (Subtype.val : Topology.Manifold.ThreeBall → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) x).toLinearMap hi).symm.trans
              (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fCap b) x).toLinearMap hk))
            ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
              (if b.1.2 then (1 : ℝˣ) else -1) • oY.orientation (fCap b x)) :
    DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientation D.orientation oY (E.trace.discardedDesc fCore fCap hboundary) := by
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
  let OM : DifferentialGeometry.ManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.Carrier 3 :=
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace], D.orientation.orientation, D.orientation.locally_constant⟩
  let OY : DifferentialGeometry.ManifoldOrientation DifferentialGeometry.Topology.Manifold.Background.ThreeModel Y 3 :=
    ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace], oY.orientation, oY.locally_constant⟩
  have hfrom (y : D.Carrier)
      (hp : ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (E.trace.discardedDesc fCore fCap hboundary) y),
        DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt D.orientation oY (E.trace.discardedDesc fCore fCap hboundary) y hf) :
      y ∈ A := by
    obtain ⟨hf, hp⟩ := hp
    have hlin : (e.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv =
        LinearEquiv.ofBijective
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (E.trace.discardedDesc fCore fCap hboundary) y).toLinearMap hf := by
      apply LinearEquiv.ext
      intro v
      change mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (e : D.Carrier → Y) y v = _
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
  have hlin : LinearEquiv.ofBijective (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (e : D.Carrier → Y) y).toLinearMap
      (e.mfderivToContinuousLinearEquiv (by simp) y).bijective =
      (e.mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv := by
    apply LinearEquiv.ext
    intro v
    rfl
  unfold DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt
  rw [hlin]
  exact hpres y

end SmoothCutCapTransition

end DifferentialGeometry.RicciFlow.Surgery.Topology
