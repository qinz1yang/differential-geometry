module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Topology.Manifold.DiffeomorphPullbackOrientation
public import DifferentialGeometry.Topology.StandardModel
public import DifferentialGeometry.Topology.ThreeManifold.CutCapReconstruction
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanThree
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

abbrev sumArrowProdContinuousLinearEquiv :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (Fin 2 ⊕ Fin 1 → ℝ) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 1) ℝ ℝ).symm.toContinuousLinearEquiv

abbrev arrowFinContinuousLinearEquiv :
    (Fin 2 ⊕ Fin 1 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 3 => ℝ)
    (finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3)

def sphereTwoTimesCircleModelEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).prodCongr (EuclideanSpace.equiv (Fin 1) ℝ)).trans
    (sumArrowProdContinuousLinearEquiv.trans
      (arrowFinContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin 3) ℝ).symm))

abbrev sphereTwoTimesCircleModelCopy :
    DifferentialGeometry.Geometry.Topology.StandardModelCopy ((𝓡 2).prod (𝓡 1))
      SphereTwoTimesCircle (EuclideanSpace ℝ (Fin 3)) :=
  DifferentialGeometry.Geometry.Topology.standardModelCopy (I := (𝓡 2).prod (𝓡 1))
    (M := SphereTwoTimesCircle) sphereTwoTimesCircleModelEquiv

theorem sphereTwoTimesCircleModelCopy_compactSpace :
    CompactSpace sphereTwoTimesCircleModelCopy.Q :=
  isCompact_univ_iff.mp (by
    simpa using (sphereTwoTimesCircleModelCopy.equiv.toHomeomorph.isCompact_image
      (s := Set.univ)).mpr isCompact_univ)

theorem connectedSpace_sphereTwoTimesCircle : ConnectedSpace SphereTwoTimesCircle :=
  @instConnectedSpaceProd _ _ _ _
    (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num)))
    (isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)))

theorem sphereTwoTimesCircleModelCopy_connectedSpace :
    ConnectedSpace sphereTwoTimesCircleModelCopy.Q :=
  (sphereTwoTimesCircleModelCopy.equiv.toHomeomorph.connectedSpace_iff).mp
    connectedSpace_sphereTwoTimesCircle

noncomputable def sphereTwoTimesCircleSmoothOrientation :
    Manifold.SmoothOrientation ((𝓡 2).prod (𝓡 1)) SphereTwoTimesCircle :=
  Manifold.smoothOrientationOfManifoldOrientation ((𝓡 2).prod (𝓡 1))
    (ThreeManifold.ConnectedSum.SeamOrientation.reindexManifoldOrientation ((𝓡 2).prod (𝓡 1))
      (finCongr sphereTwoTimesCircleOrientation.dimension_eq.symm)
      sphereTwoTimesCircleOrientation)

noncomputable def sphereTwoTimesCircleLiftSmoothOrientation :
    Manifold.SmoothOrientation (𝓡 3) sphereTwoTimesCircleModelCopy.Q :=
  Manifold.pullbackSmoothOrientation (𝓡 3) ((𝓡 2).prod (𝓡 1))
    sphereTwoTimesCircleModelCopy.equiv.symm
    sphereTwoTimesCircleModelCopy.equiv.symm.contMDiff
    (fun x => by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
        sphereTwoTimesCircleModelCopy.equiv.symm
        (by exact fun h => ENat.top_ne_zero (WithTop.coe_injective h))]
      exact (sphereTwoTimesCircleModelCopy.equiv.symm.mfderivToContinuousLinearEquiv
        (by exact fun h => ENat.top_ne_zero (WithTop.coe_injective h)) x).bijective)
    sphereTwoTimesCircleSmoothOrientation

noncomputable def sphereTwoTimesCircleLiftOrientation :
    ManifoldOrientation (𝓡 3) sphereTwoTimesCircleModelCopy.Q 3 :=
  ThreeManifold.ConnectedSum.SeamOrientation.reindexManifoldOrientation (𝓡 3)
    (finCongr DifferentialGeometry.Analysis.finrank_euclideanSpace_three)
    (Classical.choose
      (Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
        (𝓡 3) sphereTwoTimesCircleLiftSmoothOrientation))

noncomputable def sphereTwoTimesCircleLift : ConnectedClosedOrientedManifold.{0} 3 where
  Carrier := sphereTwoTimesCircleModelCopy.Q
  topology := sphereTwoTimesCircleModelCopy.topos
  charts := sphereTwoTimesCircleModelCopy.charted
  smooth := sphereTwoTimesCircleModelCopy.mfld
  hausdorff := sphereTwoTimesCircleModelCopy.t2
  compact := sphereTwoTimesCircleModelCopy_compactSpace
  orientation := sphereTwoTimesCircleLiftOrientation
  connected := sphereTwoTimesCircleModelCopy_connectedSpace

@[simp]
theorem sphereTwoTimesCircleLift_carrier :
    sphereTwoTimesCircleLift.Carrier = ULift SphereTwoTimesCircle := rfl

theorem sphereTwoTimesCircleLiftOrientation_orientation
    (x : sphereTwoTimesCircleModelCopy.Q) :
    sphereTwoTimesCircleLiftOrientation.orientation x =
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr sphereTwoTimesCircleLiftOrientation.dimension_eq)
        (sphereTwoTimesCircleLiftSmoothOrientation.val x) := by
  simp only [sphereTwoTimesCircleLiftOrientation, ThreeManifold.ConnectedSum.SeamOrientation.reindexManifoldOrientation]
  rw [Classical.choose_spec
    (Manifold.exists_manifoldOrientation_eq_of_smoothOrientation
      (𝓡 3) sphereTwoTimesCircleLiftSmoothOrientation)]

theorem sphereTwoTimesCircleLift_preservesOrientation :
    sphereTwoTimesCircleModelCopy.equiv.symm.preservesOrientation
      sphereTwoTimesCircleLiftOrientation sphereTwoTimesCircleOrientation := by
  refine Manifold.Diffeomorph.preservesOrientation_of_pullbackSmoothOrientation
    (f := sphereTwoTimesCircleModelCopy.equiv.symm)
    sphereTwoTimesCircleModelCopy.equiv.symm.contMDiff
    (fun x => by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
        sphereTwoTimesCircleModelCopy.equiv.symm
        (by exact fun h => ENat.top_ne_zero (WithTop.coe_injective h))]
      exact (sphereTwoTimesCircleModelCopy.equiv.symm.mfderivToContinuousLinearEquiv
        (by exact fun h => ENat.top_ne_zero (WithTop.coe_injective h)) x).bijective)
    sphereTwoTimesCircleSmoothOrientation
    sphereTwoTimesCircleLiftOrientation sphereTwoTimesCircleOrientation ?_ ?_
  · intro y
    rfl
  · intro x
    rw [sphereTwoTimesCircleLiftOrientation_orientation x]
    rfl

theorem isSphereTwoTimesCircleFactor_sphereTwoTimesCircleLift :
    isSphereTwoTimesCircleFactor sphereTwoTimesCircleLift :=
  ⟨sphereTwoTimesCircleModelCopy.equiv.symm, sphereTwoTimesCircleLift_preservesOrientation⟩

end DifferentialGeometry.Topology
