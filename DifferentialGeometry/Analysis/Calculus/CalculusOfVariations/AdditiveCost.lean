module

public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace DifferentialGeometry

theorem prefix_le_of_additiveCost_le {ι X : Type*}
    (C Cprefix Csuffix : (ι → ℝ → X) → ℝ) (γ δ : ι → ℝ → X)
    (hCγ : C γ = Cprefix γ + Csuffix γ)
    (hCδ : C δ = Cprefix δ + Csuffix δ)
    (hsuffix : Csuffix δ = Csuffix γ)
    (h : C γ ≤ C δ) :
    Cprefix γ ≤ Cprefix δ := by
  rw [hCγ, hCδ, hsuffix] at h
  exact (add_le_add_iff_right (Csuffix γ)).mp h


theorem isMinOn_prefix_of_additiveCost {ι X : Type*}
    (C Cprefix Csuffix : (ι → ℝ → X) → ℝ) (γ δ : ι → ℝ → X) (cut : ι)
    (haddC : ∀ α, C α = Cprefix α + Csuffix α)
    (hcut : δ cut = γ cut)
    (hsuffix : ∀ α, α cut = γ cut → Csuffix α = Csuffix γ)
    (hmin : ∀ α, C γ ≤ C α) :
    Cprefix γ ≤ Cprefix δ := by
  exact prefix_le_of_additiveCost_le C Cprefix Csuffix γ δ
    (haddC γ) (haddC δ) (hsuffix δ hcut) (hmin δ)

end DifferentialGeometry
