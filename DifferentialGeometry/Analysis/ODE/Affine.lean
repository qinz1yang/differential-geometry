module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Tactic

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem eq_affine_of_hasDerivAt_of_eventually_eq {φ h : ℝ → ℝ} {K : NNReal}
    (hφ : LipschitzWith K φ) {l r κ : ℝ} (hκ : 0 < κ)
    (hφ1 : ∀ y, |y - l| < r → φ y = κ)
    (hh : ∀ s, HasDerivAt h (φ (h s)) s)
    (h0 : |h 0 - l| < r) {s : ℝ} (hs : |h 0 + κ * s - l| < r) :
    h s = h 0 + κ * s := by
  set a := (l - r - h 0) / κ
  set b := (l + r - h 0) / κ
  have hab (t : ℝ) : t ∈ Ioo a b ↔ |h 0 + κ * t - l| < r := by
    rw [mem_Ioo, div_lt_iff₀ hκ, lt_div_iff₀ hκ, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h0ab : (0 : ℝ) ∈ Ioo a b := (hab 0).mpr (by simpa using h0)
  have hEq := ODE_solution_unique_of_mem_Ioo (v := fun _ y => φ y) (s := fun _ => univ)
    (K := K) (f := h) (g := fun t => h 0 + κ * t) (fun _ _ => hφ.lipschitzOnWith) h0ab
    (fun t _ => ⟨hh t, mem_univ _⟩)
    (fun t ht => ⟨by
      rw [hφ1 _ ((hab t).mp ht)]
      simpa using ((hasDerivAt_id t).const_mul κ).const_add (h 0), mem_univ _⟩) (by simp)
  exact hEq ((hab s).mpr hs)

end DifferentialGeometry.Analysis.ODE
