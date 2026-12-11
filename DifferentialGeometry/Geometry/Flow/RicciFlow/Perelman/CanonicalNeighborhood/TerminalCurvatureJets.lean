module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.TerminalRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRegularity
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

section Ancient

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

theorem terminalJetContinuous_of_ancientFlow
    (F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    TerminalJetContinuous (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F 0 := by
  intro k x v
  exact solution_nablaKRm04_eval_continuousWithinAt_terminal F.S F.isSolution
    (a := (-1 : ℝ)) (b := 0) (by norm_num) (fun _ ht => ht.2)
    (fun _ ht => ht.2) k x v

theorem isAncientKappaSolutionTerminal_of_ancient {kappa : ℝ} {D : Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D}
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) :
    IsAncientKappaSolutionTerminal (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F := by
  refine ⟨hF, ?_⟩
  intro k x v
  apply solution_nablaKRm04_eval_continuousWithinAt_terminal F.S F.isSolution
    (a := (-1 : ℝ)) (b := 0) (by norm_num) _ _ k x v
  · intro t ht
    rw [hF.carrier_eq]
    exact ht.2
  · intro t ht
    rw [hF.regular_eq]
    exact ht.2

end Ancient

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
