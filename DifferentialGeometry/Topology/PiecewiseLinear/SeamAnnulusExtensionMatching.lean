module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallReplacement
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskPair
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusTopology

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_map_matching_rim_collars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W₀ W₁ : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ₀ ρ₁ : E × ℝ → E}
    (hρ₀ : IsPLHomeomorphOn ρ₀ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W₀)
    (hρ₁ : IsPLHomeomorphOn ρ₁ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W₁)
    (hzero₀ : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ₀ (z, c) = z)
    (hzero₁ : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ₁ (z, c) = z)
    (hW₀A : W₀ ⊆ A) (hW₁A : W₁ ⊆ A)
    (hdis₀ : Disjoint W₀ (φ '' (stdSimplexBoundary 2 ×ˢ {1})))
    (hdis₁ : Disjoint W₁ (φ '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    ∃ F : E → E, IsPLHomeomorphOn F A A ∧
      EqOn F id (φ '' (stdSimplexBoundary 2 ×ˢ {0})) ∧
      F '' (φ '' (stdSimplexBoundary 2 ×ˢ {1})) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ∀ t ∈ Icc c d,
        F (ρ₀ (z, t)) = ρ₁ (z, t) := by
  rcases lt_or_ge c d with hlt | hge
  · exact exists_annulus_homeomorph_matching_rim_collars hφ hρ₀ hρ₁ hzero₀ hzero₁
      hW₀A hW₁A hdis₀ hdis₁
  · exact absurd hcd (not_lt.mpr hge)

end DifferentialGeometry.Topology.PiecewiseLinear
