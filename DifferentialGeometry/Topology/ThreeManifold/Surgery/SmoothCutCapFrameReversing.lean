module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.BoundaryFrameReduction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCappingCompletion
import all DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCapInstance
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.Manifold.Background.Defs
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Manifold.Orientation
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapTransitionSkeleton
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCap
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.StandardNeckCutCapInstance

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology (standardNeckCapSum_false_apply)

attribute [local instance] Topology.ThreeManifold.Surgery.threeBallChartedSpace Topology.ThreeManifold.Surgery.threeBall_isManifold

theorem nonempty_smoothCutCapCompletion_standardNeckCutCapTransition
    (h : StandardNeckCutCapInputs)
    (hout : (SphericalTubeSystem.ofSmoothCutCapTransition
      (standardNeckCutCapTransition h).toSmoothCutCapTransition)
        |>.outwardNormalFirstIsStandardSphereOrientation) :
    Nonempty (SmoothCutCapCompletion
      (standardNeckCutCapTransition h).toSmoothCutCapTransition) :=
  SmoothCutCapTransition.nonempty_smoothCutCapCompletion_of_attaching_eq_refl _
    (fun _ => rfl) hout

theorem standardNeckCutCapTransition_nondegenerate (h : StandardNeckCutCapInputs) :
    Nonempty (standardNeckCutCapTransition h).trace.tubes.Index ∧
      (standardNeckCutCapTransition h).trace.tubes.core ≠ Set.univ ∧
      (standardNeckTubeSystem.removedBand PUnit.unit).Nonempty ∧
      (standardNeckCutCapTransition h).trace.tubes.boundarySphere (PUnit.unit, false) ≠
        (standardNeckCutCapTransition h).trace.tubes.boundarySphere (PUnit.unit, true) :=
  standardNeckCutCap_nondegenerate

theorem standardNeckCapping_cap_false_apply (y : Topology.Manifold.ThreeBall) :
    standardNeckCapping.cap (PUnit.unit, false) y = Sum.inl (standardNeckCapFun false y) := by
  rw [← standardNeckCapSum_false_apply y]
  rfl

theorem not_orientation_map_eq_of_sphereOutwardDeterminant_not_pos
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hframe : ¬ 0 < sphereOutwardDeterminant 3 (standardNeckCapFun false 0)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map L)) :
    ¬ (Orientation.map (Fin 3) L
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation =
      (sphereThreeStage.sum sphereThreeStage).orientation.orientation
        (standardNeckCapping.cap (PUnit.unit, false) 0)) := by
  intro heq
  have htarget : (sphereThreeStage.sum sphereThreeStage).orientation.orientation
      (standardNeckCapping.cap (PUnit.unit, false) 0) =
      (sphereOrientation 3 (by decide)).orientation (standardNeckCapFun false 0) := by
    rw [standardNeckCapping_cap_false_apply 0]
    exact (OrientedThreeStage.sum_orientation_inl sphereThreeStage sphereThreeStage
      (standardNeckCapFun false 0)).trans rfl
  have hb : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map L).orientation =
      (sphereOrientation 3 (by decide)).orientation (standardNeckCapFun false 0) := by
    rw [Module.Basis.orientation_map, ← htarget]
    exact heq
  exact hframe ((sphereOrientation_characterization 3 (by decide) _ _).mp hb)

end DifferentialGeometry.RicciFlow.Surgery.Topology
