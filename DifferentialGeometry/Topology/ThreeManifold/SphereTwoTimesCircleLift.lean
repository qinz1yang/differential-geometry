module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DifferentialGeometry.Topology.Manifold.DiffeomorphPullbackOrientation
public import DifferentialGeometry.Topology.Manifold.ModelChange.StandardModel
public import DifferentialGeometry.Topology.ThreeManifold.CutCapReconstruction
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanThree
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift.Defs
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
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.SuccPred.Nat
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

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

@[simp]
theorem sphereTwoTimesCircleLift_carrier :
    sphereTwoTimesCircleLift.Carrier = ULift SphereTwoTimesCircle := rfl

theorem sphereTwoTimesCircleLiftOrientation_orientation
    (x : sphereTwoTimesCircleModelCopy.Q) :
    sphereTwoTimesCircleLiftOrientation.orientation x =
      Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr sphereTwoTimesCircleLiftOrientation.dimension_eq)
        (sphereTwoTimesCircleLiftSmoothOrientation.val x) := by
  simp only [sphereTwoTimesCircleLiftOrientation, DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.reindexManifoldOrientation]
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
