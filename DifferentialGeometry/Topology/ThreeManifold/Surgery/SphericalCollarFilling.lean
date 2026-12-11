module

public import Mathlib.Analysis.Normed.Group.Basic
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.ThreeBallChartDictionary
public import DifferentialGeometry.Topology.Ehresmann.Interval
public import DifferentialGeometry.Topology.ThreeManifold.MarkedBallRealization
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import DifferentialGeometry.Analysis.Normed.RadialExtension
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.Homotopy.LoopModel.Defs
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapTransitionSkeleton

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

theorem neckPoint_apply_last (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ) : neckPoint u t (Fin.last 3) = t / 4 := by
  rw [neckPoint, WithLp.ofLp_toLp]
  simp only [snocR_last]

theorem neckPoint_apply_castSucc (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ) (i : Fin 3) :
    neckPoint u t i.castSucc = Real.sqrt (1 - (t / 4) ^ 2) * (u : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) i := by
  rw [neckPoint, WithLp.ofLp_toLp]
  simp only [snocR_castSucc]

theorem neckPoint_zero (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    neckPoint u 0 = WithLp.toLp 2 (snocR (fun i : Fin 3 => (u : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) i) 0) := by
  rw [neckPoint]
  norm_num

theorem collarHeight_eq_four_mul_neckPoint (u : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (t : ℝ) :
    t = 4 * neckPoint u t (Fin.last 3) := by
  rw [neckPoint_apply_last]
  ring

theorem standardNeckCapPointAmbient_apply_last (side : Bool) (v : Topology.Manifold.ThreeBall) :
    standardNeckCapPointAmbient side (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (Fin.last 3) =
      (if side then -standardNeckCapCAmbient (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        else standardNeckCapCAmbient (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) := by
  rw [standardNeckCapPointAmbient, WithLp.ofLp_toLp]
  simp only [snocR_last]

theorem standardNeckCapPointAmbient_apply_castSucc (side : Bool) (v : Topology.Manifold.ThreeBall) (i : Fin 3) :
    standardNeckCapPointAmbient side (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) i.castSucc =
      (standardNeckCapUAmbient (v : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).ofLp i := by
  rw [standardNeckCapPointAmbient, WithLp.ofLp_toLp]
  simp only [snocR_castSucc]

end DifferentialGeometry.Topology.ThreeManifold.Surgery
