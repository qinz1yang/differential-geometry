module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Necks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem BallHandleCycle.exists_necks_centre_mem {W : CompactCarrier.{u}} (C : BallHandleCycle W)
    (hprod : C.RimProduct) (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) :
    ∃ ε : ℝ, 0 < ε ∧
    ∃ N : Fin C.len → Bool → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) W.model
        (EuclideanSpace ℝ (Fin 2) × ℝ) W.Carrier ∞,
      (∀ k b, N k b 0 ∈ range (C.ball (rimBall C.len k b)).map ∩ range (C.handle k).map) ∧
      ∀ k b k' b', (k, b) ≠ (k', b') →
        Disjoint (N k b '' closedNeckDomain ε) (N k' b' '' closedNeckDomain ε) := by
  obtain ⟨ε, hε, -, N, hsrc, hdisj, hball, hhandle, -⟩ := C.exists_necks_of_rimProduct hprod hint
  have htwo : (0 : ℝ) ≤ 2 * ε := mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hε.le
  have hbox : (0 : EuclideanSpace ℝ (Fin 2) × ℝ) ∈ closedNeckDomain ε := by
    constructor
    · change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 + 2 * ε
      rw [norm_zero]
      exact add_nonneg zero_le_one htwo
    · change |(0 : ℝ)| ≤ 2 * ε
      rw [abs_zero]
      exact htwo
  have himg : ∀ k b, N k b '' closedNeckDomain ε ⊆ (N k b).target := fun k b =>
    image_subset_iff.mpr fun q hq => (N k b).map_source (hsrc k b hq)
  refine ⟨ε, hε, N, ?_, ?_⟩
  · intro k b
    refine ⟨(hball k b (hsrc k b hbox)).mpr le_rfl,
      (hhandle k b (hsrc k b hbox)).mpr ⟨le_rfl, ?_⟩⟩
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  · intro k b k' b' hne
    exact (hdisj k b k' b' hne).mono (himg k b) (himg k' b')

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
