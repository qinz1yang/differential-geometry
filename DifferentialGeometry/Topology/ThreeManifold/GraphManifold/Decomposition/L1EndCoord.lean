module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Standard

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem endCoord_mem_Icc (b : Bool) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    endCoord b s ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact ⟨hs, hs'⟩
  · exact ⟨by simp [endCoord]; linarith, by simp [endCoord]; linarith⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
