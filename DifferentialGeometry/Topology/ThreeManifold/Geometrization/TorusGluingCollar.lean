module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

theorem univ_prod_Ioo_half_subset_signedCollarSource :
    (univ ×ˢ Ioo (-1/2 : ℝ) (1/2) : Set (Torus × ℝ)) ⊆ signedCollarSource := by
  rintro ⟨t, s⟩ ⟨-, h1, h2⟩
  exact ⟨by linarith, by linarith⟩

theorem mem_signedCollarSource {s : ℝ} (p : Torus) (h1 : -1 < s) (h2 : s < 1) :
    (p, s) ∈ signedCollarSource := by
  simp only [signedCollarSource, Set.mem_ofPred_eq]; exact ⟨h1, h2⟩

end DifferentialGeometry.Topology.ThreeManifold
