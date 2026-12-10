module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpaceProd
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold
attribute [local instance] uliftChartedSpace isManifold_ulift

local instance edgeDiskCharts : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  Handle.closedCellChartedSpaceSucc 1
local instance edgeDiskSmooth : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  Handle.closedCellIsManifold 1

def edgeHandleCoordinates : ((EuclideanSpace ℝ (Fin 2)) × ℝ) ≃L[ℝ] (EuclideanSpace ℝ (Fin 3)) :=
  (ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
    AddCircle.euclideanSpaceFinOneContinuousLinearEquivReal.symm).trans
      DifferentialGeometry.Manifold.euclideanHalfSpaceProdCoordinates

def edgeHandleNorth : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨EuclideanSpace.single 0 1, by simp⟩

def edgeHandleInclusion : ClosedCell 2 × Icc (0 : ℝ) 1 → (EuclideanSpace ℝ (Fin 2)) × ℝ :=
  Prod.map Subtype.val Subtype.val

private theorem edgeHandleInclusion_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) × ℝ) ∞ edgeHandleInclusion := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).contMDiff
      |>.prodMap (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))

private theorem edgeHandleInclusion_bijective (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) × ℝ)
      edgeHandleInclusion p) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hi :=
    (DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion 1).prodMap
      (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1))
  exact DifferentialGeometry.Topology.Manifold.bijective_mfderiv_of_isImmersionAt
    ((𝓡∂ 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) edgeHandleInclusion p
    (hi.isImmersion.isImmersionAt p) (by simp)

def edgeHandleEuclidean : ClosedCell 2 × Icc (0 : ℝ) 1 → (EuclideanSpace ℝ (Fin 3)) :=
  edgeHandleCoordinates ∘ edgeHandleInclusion

private theorem edgeHandleEuclidean_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ edgeHandleEuclidean :=
  edgeHandleCoordinates.contDiff.contMDiff.comp edgeHandleInclusion_smooth

private theorem edgeHandleEuclidean_bijective (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) edgeHandleEuclidean p) := by
  unfold edgeHandleEuclidean
  rw [mfderiv_comp p (edgeHandleCoordinates.contDiff.contMDiff.mdifferentiableAt
    (show (∞ : ℕ∞ω) ≠ 0 by simp))
    (edgeHandleInclusion_smooth.mdifferentiableAt (by simp))]
  exact (edgeHandleCoordinates.toDiffeomorph.mfderivToContinuousLinearEquiv
    (by simp) (edgeHandleInclusion p)).bijective.comp (edgeHandleInclusion_bijective p)

def edgeHandleSphere : ClosedCell 2 × Icc (0 : ℝ) 1 → (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (stereographic' 3 edgeHandleNorth).symm ∘ edgeHandleEuclidean

theorem edgeHandleSphere_smooth :
    ContMDiff ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) ∞ edgeHandleSphere :=
  (DifferentialGeometry.Topology.Manifold.stereographicInverse_isLocalDiffeomorph
    (n := 3) edgeHandleNorth).contMDiff.comp edgeHandleEuclidean_smooth

private theorem edgeHandleSphere_bijective (p : ClosedCell 2 × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) edgeHandleSphere p) := by
  have hs := DifferentialGeometry.Topology.Manifold.stereographicInverse_isLocalDiffeomorph
    (n := 3) edgeHandleNorth
  unfold edgeHandleSphere
  rw [mfderiv_comp p (hs.contMDiff.mdifferentiableAt (by simp))
    (edgeHandleEuclidean_smooth.mdifferentiableAt (by simp))]
  exact ((hs (edgeHandleEuclidean p)).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
    (edgeHandleEuclidean_bijective p)

theorem edgeHandleSphere_injective : Injective edgeHandleSphere := by
  apply ((stereographic' 3 edgeHandleNorth).symm.isOpenEmbedding (by simp)).injective.comp
  apply edgeHandleCoordinates.injective.comp
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def standardEdgeHandle : EdgeHandle (Geometrization.carrier standardThreeSphereLift.{u}) where
  map := standardThreeSphereLiftDiffeomorph.{u} ∘ edgeHandleSphere
  smooth := standardThreeSphereLiftDiffeomorph.{u}.contMDiff.comp edgeHandleSphere_smooth
  mfderiv_bijective p := by
    rw [mfderiv_comp p
      (standardThreeSphereLiftDiffeomorph.{u}.contMDiff.mdifferentiableAt (by simp))
      (edgeHandleSphere_smooth.mdifferentiableAt (by simp))]
    change Bijective ((mfderiv (𝓡 3) (𝓡 3)
      (ULift.up : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (edgeHandleSphere p)).comp
        (mfderiv ((𝓡∂ 2).prod (𝓡∂ 1)) (𝓡 3) edgeHandleSphere p))
    rw [mfderiv_ulift_up]
    exact edgeHandleSphere_bijective p
  injective := standardThreeSphereLiftDiffeomorph.{u}.injective.comp edgeHandleSphere_injective
  interior := by
    intro x hx
    exact BoundarylessManifold.isInteriorPoint

theorem standardEdgeHandle_endDisks_disjoint :
    Disjoint (standardEdgeHandle.{u}.endDisk false) (standardEdgeHandle.{u}.endDisk true) := by
  rw [disjoint_iff_inter_eq_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨a, ha⟩ := hy.1
  obtain ⟨b, hb⟩ := hy.2
  have heq := standardEdgeHandle.{u}.injective (ha.trans hb.symm)
  have hend := congrArg (fun z : ClosedCell 2 × Icc (0 : ℝ) 1 => z.2.val) heq
  norm_num [iccEnd] at hend

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
