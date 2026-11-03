module

public import DifferentialGeometry.Topology.Handle.Embedding

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

private local instance (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩

def closedCellDiffeomorphClosedBall (n : ℕ)
    [ChartedSpace (EuclideanHalfSpace (n + 1))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    [IsManifold (𝓡∂ (n + 1)) ∞
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (hball : Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞
      (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1)))) :
    Diffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (ClosedCell (n + 1))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∞ := by
  let e : ClosedCell (n + 1) ≃
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    Equiv.subtypeEquivRight (fun x => by simp [Metric.mem_closedBall, dist_eq_norm])
  have hec : Continuous e := continuous_subtype_val.subtype_mk _
  have hce : Continuous e.symm := continuous_subtype_val.subtype_mk _
  refine ⟨e, ?_, ?_⟩
  · apply (ContMDiff.iff_comp_isImmersion hball.isImmersion).mpr
    exact ⟨hec, (closedCellInclusion_isSmoothEmbedding n).contMDiff⟩
  · apply (ContMDiff.iff_comp_isImmersion
      (closedCellInclusion_isSmoothEmbedding n).isImmersion).mpr
    exact ⟨hce, hball.contMDiff⟩

@[simp] theorem closedCellDiffeomorphClosedBall_apply (n : ℕ)
    [ChartedSpace (EuclideanHalfSpace (n + 1))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    [IsManifold (𝓡∂ (n + 1)) ∞
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (hball : Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞
      (Subtype.val : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))))
    (x : ClosedCell (n + 1)) :
    (closedCellDiffeomorphClosedBall n hball x :
      EuclideanSpace ℝ (Fin (n + 1))) = x := rfl

end DifferentialGeometry.Topology.Handle
