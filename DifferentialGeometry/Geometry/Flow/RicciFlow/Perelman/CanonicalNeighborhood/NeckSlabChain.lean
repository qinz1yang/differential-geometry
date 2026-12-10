module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps : ℝ} {x : M} {t a b : ℝ}

def OrderedNeckChain.singleInterval (nk : StrongNeck S D eps x t)
    (hab : a < b) (ha : -eps⁻¹ < a) (hb : b < eps⁻¹) :
    OrderedNeckChain S D eps t (nk.map '' (univ ×ˢ Icc a b)) where
  count := 1
  count_pos := by norm_num
  centers := fun _ => x
  necks := fun _ => nk
  lo := fun _ => a
  hi := fun _ => b
  lo_lt_hi := fun _ => hab
  inside := fun _ y hy => nk.domain ⟨hy.1, ha.trans_le hy.2.1, hy.2.2.trans_lt hb⟩
  swept_eq := (iUnion_const _).symm
  transition_increasing := by intro i j hij; simp at hij

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
