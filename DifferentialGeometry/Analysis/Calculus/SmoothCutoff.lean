module

public import DifferentialGeometry.Analysis.Calculus.Interpolation.AffineNeck

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_strictMono_plateau {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ f g : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ StrictMono f ∧ (∀ ρ, g (f ρ) = ρ) ∧
      (∀ y, f (g y) = y) ∧ (∀ ρ, ρ ≤ 1 / 4 → f ρ = ρ) ∧ (∀ ρ, ρ ≤ 1 / 4 → g ρ = ρ) ∧
      ∀ ρ, 1 / 2 ≤ ρ → f ρ = 1 + δ * (ρ - 1) := by
  have hgap : |δ - 1| * (1 / 8) ≤ (1 - 5 * δ / 8) - 3 / 8 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨h, hmono, h0, h1⟩ := exists_neckProfile (a := 1 / 8) (m₀ := δ) (m₁ := 1)
    (c₀ := 1 - 5 * δ / 8) (c₁ := 3 / 8) (by norm_num) hδ one_pos hgap
  have hf : ∀ ρ, ρ ≤ 1 / 4 → h (ρ - 3 / 8) = ρ := by
    intro ρ hρ
    rw [h1 _ (by linarith)]
    ring
  refine ⟨fun ρ => h (ρ - 3 / 8), fun y => h.symm y + 3 / 8,
    (contMDiff_iff_contDiff.mp h.contMDiff).comp (contDiff_id.sub contDiff_const),
    (contMDiff_iff_contDiff.mp h.symm.contMDiff).add contDiff_const,
    fun a b hab => hmono (by linarith), ?_, ?_, hf, ?_, ?_⟩
  · intro ρ
    change h.symm (h (ρ - 3 / 8)) + 3 / 8 = ρ
    rw [Diffeomorph.symm_apply_apply]
    ring
  · intro y
    change h (h.symm y + 3 / 8 - 3 / 8) = y
    rw [add_sub_cancel_right, Diffeomorph.apply_symm_apply]
  · intro ρ hρ
    change h.symm ρ + 3 / 8 = ρ
    conv_lhs => rw [← hf ρ hρ, Diffeomorph.symm_apply_apply]
    ring
  · intro ρ hρ
    change h (ρ - 3 / 8) = _
    rw [h0 _ (by linarith)]
    ring

end DifferentialGeometry.Analysis
