module

public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Pointwise

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

def componentTimeShift (c : ConnectedComponents P.Carrier) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.componentOpen c) := by
  let : CompactSpace (P.componentOpen c) := P.component_compact c
  exact (solutionOnRestrictOpen (G.flow.timeShift a) (P.componentOpen c))

theorem componentTimeShift_metric (c : ConnectedComponents P.Carrier) (t : ℝ) :
    (G.componentTimeShift c).metric t =
      (G.flow.metric (t + a)).restrictOpen (P.componentOpen c) := rfl

theorem componentTimeShift_scalar (c : ConnectedComponents P.Carrier)
    (t : ℝ) (x : P.componentOpen c) :
    (G.componentTimeShift c).scalar t x = G.flow.scalar (t + a) x.val := by
  let : CompactSpace (P.componentOpen c) := P.component_compact c
  exact scalar_restrictOpen (G.flow.timeShift a) (P.componentOpen c) t x

theorem isSolutionOn_componentTimeShift (c : ConnectedComponents P.Carrier) :
    RicciFlow.IsSolutionOn (G.componentTimeShift c)
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (s - a) (sub_pos.mpr G.lt)) := by
  let : CompactSpace (P.componentOpen c) := P.component_compact c
  apply RicciFlow.isSolutionOn_timeRestrict (D := (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).timeShift a) _
  · rw [Analysis.TimeInterval.RealTimeInterval.timeShift_closedOpen_carrier]
    exact Subset.rfl
  · rw [Analysis.TimeInterval.RealTimeInterval.timeShift_closedOpen_regular]
    exact Subset.rfl
  · exact isSolutionOn_restrictOpen _ (RicciFlow.isSolutionOn_timeShift G.equation a) (P.componentOpen c)

theorem componentTimeShift_scalar_left_derivative (c : ConnectedComponents P.Carrier)
    (t : ℝ) (x : P.componentOpen c) :
    derivWithin (fun u => (G.componentTimeShift c).scalar u x) (Iic t) t =
      derivWithin (fun u => G.flow.scalar u x.val) (Iic (t + a)) (t + a) := by
  simp only [G.componentTimeShift_scalar]
  rw [derivWithin_comp_add_const (fun u => G.flow.scalar u x.val)]
  congr 1
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change a + y ≤ t + a
    have hy' : y ≤ t := hy
    linarith
  · intro hz
    refine ⟨z - a, ?_, by simp⟩
    change z - a ≤ t
    change z ≤ t + a at hz
    linarith

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
