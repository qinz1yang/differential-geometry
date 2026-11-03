module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.QuotientEquivalence

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}
  {P Y W : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
  [TopologicalSpace Y] [ChartedSpace H₂ Y] [TopologicalSpace W] [ChartedSpace H₃ W]

theorem nonempty_diffeomorph_of_same_fibres
    (p : P → Y) (hp : IsLocalDiffeomorph I₁ I₂ ∞ p) (hps : Surjective p)
    (q : P → W) (hq : IsLocalDiffeomorph I₁ I₃ ∞ q) (hqs : Surjective q)
    (hfib : ∀ a b, p a = p b ↔ q a = q b) :
    Nonempty (Y ≃ₘ⟮I₂, I₃⟯ W) := by
  obtain ⟨D, -, -⟩ := hp.exists_diffeomorph_of_fibers hps hq hqs hfib
  exact ⟨D⟩

end DifferentialGeometry.Topology.Manifold
