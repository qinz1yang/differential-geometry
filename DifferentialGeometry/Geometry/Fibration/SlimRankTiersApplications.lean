module

public import DifferentialGeometry.Geometry.Fibration.SlimRankTiers

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem slim_reference_bounds_of_preimage
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) (hσs : 0 < σs)
    (hσs1 : σs < 1 / 100) (hβ : β 1 ≤ min (1 / (1000 * (1000000 * Δ))) (1 / 2 / 100))
    (i : L.slim.finite_centres.toFinset) {p q : X} (hp : p ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1))
    (hη : |(L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p| ≤ 8 * 10 ^ 5 * Δ)
    (hpq : cgpProjMap L Z (cgpSlimProjectionTags L Z) q = cgpProjMap L Z (cgpSlimProjectionTags L Z) p) :
    q ∈ ball i.1 (95 / 100 * (1000000 * Δ) * ρ i.1) ∧
      (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q =
        (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord p ∧
      (∃ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w w = 1 ∧
        9 / 10 < mvfderiv 𝓘(ℝ, E3) (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord
          q w) ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) q,
        |mvfderiv 𝓘(ℝ, E3) (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q w| ≤
          2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q w w) := by
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hcut, hcoord⟩ := slim_cutoff_and_coord_eq_of_cgpProjMap_eq L Z i hp hη hpq
  have hsupp : q ∈ tsupport (L.slim.cutoff i.1) := by
    apply subset_tsupport
    rw [Function.mem_support, hcut]
    exact one_ne_zero
  obtain ⟨h1, h2, -, -⟩ := slim_row L hΔ0 hi
  have hqD : q ∈ ball i.1 (95 / 100 * (1000000 * Δ) * ρ i.1) := by
    have h := h2 (h1 hsupp)
    rw [mem_ball] at h ⊢
    have he : 950000 * Δ * ρ i.1 = 95 / 100 * (1000000 * Δ) * ρ i.1 := by ring
    rw [he] at h
    exact h
  obtain ⟨hlow, hup⟩ := slim_reference_bounds L.slim hΔ hσs hσs1 hβ hi hqD
  exact ⟨hqD, hcoord, hlow, hup⟩

end DifferentialGeometry.Geometry.Collapse
