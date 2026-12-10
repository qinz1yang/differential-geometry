module

public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Homotopy.LoopModel

def SpatialNeck.mono {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {p : M} {e f : ℝ}
    (nk : SpatialNeck g e p) (hef : e ≤ f) (hf : f < 1 / 11) : SpatialNeck g f p where
  eps_pos := nk.eps_pos.trans_le hef
  eps_small := hf
  Q_pos := nk.Q_pos
  cylinder := nk.cylinder
  map := nk.map
  center := nk.center
  center_eq := nk.center_eq
  domain := by
    have hinv := inv_anti₀ nk.eps_pos hef
    exact fun y hy => nk.domain ⟨hy.1, (neg_le_neg hinv).trans_lt hy.2.1, hy.2.2.trans_le hinv⟩
  comparison := by
    have hinv := inv_anti₀ nk.eps_pos hef
    exact DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono nk.comparison
      (fun y hy => ⟨hy.1, (neg_le_neg hinv).trans_lt hy.2.1, hy.2.2.trans_le hinv⟩)
      (Nat.ceil_le_ceil hinv) hef

end DifferentialGeometry.Geometry.Neck
