module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

namespace IsAlgCurvForm

variable {S : Type*} [AddCommGroup S] [Module ℝ S]
  {R : S → S → S → S → ℝ}

theorem sectional_expansion (hR : IsAlgCurvForm R) (e U V : S) (a b : ℝ)
    (hUVU : R U V U e = 0) (hUVV : R U V V e = 0) :
    R (a • e + U) (b • e + V) (b • e + V) (a • e + U) =
      a ^ 2 * R e V V e - 2 * a * b * R e U V e +
        b ^ 2 * R e U U e + R U V V U := by
  have hs₂ (c : ℝ) (x y z w : S) : R x (c • y) z w = c * R x y z w := by
    rw [hR.anti_first, hR.smul_left, hR.anti_first y x]
    ring
  have hs₃ (c : ℝ) (x y z w : S) : R x y (c • z) w = c * R x y z w := by
    rw [hR.pair_swap, hR.smul_left, hR.pair_swap z w]
  have hs₄ (c : ℝ) (x y z w : S) : R x y z (c • w) = c * R x y z w := by
    rw [hR.anti_last, hs₃, hR.anti_last x y w]
    ring
  have hfirst (x y z : S) : R x x y z = 0 := by
    have hh := hR.anti_first x x y z
    linarith
  have hlast (x y z : S) : R x y z z = 0 := by
    have hh := hR.anti_last x y z z
    linarith
  have hmix : R e V U e = R e U V e := by
    have hh := hR.bianchi e V U e
    have hh' := hR.anti_first U e V e
    rw [hlast] at hh
    linarith
  have h₁ : R e V V U = 0 := by
    rw [hR.pair_swap, hR.anti_first, hR.anti_last, hUVV]
    ring
  have h₂ : R U e V U = 0 := by
    rw [hR.pair_swap, hR.anti_first, hUVU]
    ring
  have h₃ : R U V e U = 0 := by
    rw [hR.anti_last, hUVU]
    ring
  have h₄ : R e V e U = -R e U V e := by rw [hR.anti_last, hmix]
  have h₅ : R U e V e = -R e U V e := hR.anti_first _ _ _ _
  have h₆ : R U e e U = R e U U e := by rw [hR.anti_first, hR.anti_last e U]; ring
  simp only [hR.add_left, hR.add_two, hR.add_three, hR.add_four,
    hR.smul_left, hs₂, hs₃, hs₄, hfirst, hlast,
    hUVV, h₁, h₂, h₃, h₄, h₅, h₆]
  ring

end IsAlgCurvForm

end DifferentialGeometry.Geometry.Curvature
