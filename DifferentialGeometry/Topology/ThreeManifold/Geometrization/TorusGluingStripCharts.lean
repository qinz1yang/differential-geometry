module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.TorusGluing
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem bijective_mfderiv_of_stripCharts {W : CompactCarrier.{u}} {Ψ : Torus × ℝ → W.Carrier}
    (hchart : ∀ a b u v : ℝ, 0 < b → b * (v - u) ≤ 1 →
      ∃ d : PartialDiffeomorph signedCollarModel W.model (Torus × ℝ) W.Carrier ∞,
        d.source = univ ×ˢ Ioo u v ∧ (d : Torus × ℝ → W.Carrier) = fun q => Ψ (q.1, a + b * q.2))
    (q : Torus × ℝ) : Bijective (mfderiv signedCollarModel W.model Ψ q) := by
  obtain ⟨d, hds, hdf⟩ := hchart 0 1 (q.2 - 1 / 2) (q.2 + 1 / 2) one_pos (by linarith)
  have hq : q ∈ d.source := by
    rw [hds]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hdΨ : (d : Torus × ℝ → W.Carrier) = Ψ := by
    rw [hdf]
    funext r
    simp
  have hloc : IsLocalDiffeomorphAt signedCollarModel W.model ∞ Ψ q := by
    rw [← hdΨ]
    exact d.isLocalDiffeomorphAt _ _ _ hq
  obtain ⟨L, hL⟩ := hloc.isInvertible_mfderiv (by simp)
  rw [← hL]
  exact L.bijective

end DifferentialGeometry.Topology.ThreeManifold
