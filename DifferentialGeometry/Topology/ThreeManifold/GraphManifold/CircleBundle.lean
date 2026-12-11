module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleBundle

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem range_annulusParam {W : CompactCarrier.{u}}
    (R : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleBundle W)
    (e : R.domain ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ (R.Base × Circle))
    (he : ∀ x, (e x).1 = R.proj x) (γ : Icc (0 : ℝ) 1 → R.Base) :
    range (fun q : Circle × Icc (0 : ℝ) 1 => (e.symm (γ q.2, q.1)).val) =
      R.tube (range γ) := by
  have h : (fun q : Circle × Icc (0 : ℝ) 1 => (e.symm (γ q.2, q.1)).val) =
      R.annulusParam e γ := rfl
  rw [h]
  exact DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CircleBundle.range_annulusParam
    R e he γ

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
