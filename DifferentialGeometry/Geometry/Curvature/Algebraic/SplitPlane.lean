module

public import DifferentialGeometry.Geometry.Curvature.Algebraic.Form

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

namespace IsAlgCurvForm

variable {S : Type*} [AddCommGroup S] [Module ℝ S]
variable {R : S → S → S → S → ℝ}

theorem split_plane (hR : IsAlgCurvForm R) (e U V : S) (a b : ℝ)
    (hU : R U V U e = 0) (hV : R U V V e = 0) :
    R (a • e + U) (b • e + V) (b • e + V) (a • e + U) =
      R e (a • V - b • U) (a • V - b • U) e + R U V V U := by
  have hs2 (c : ℝ) (x y z t : S) : R x (c • y) z t = c * R x y z t := by
    rw [hR.anti_first, hR.smul_left, hR.anti_first y x]
    ring
  have hs3 (c : ℝ) (x y z t : S) : R x y (c • z) t = c * R x y z t := by
    rw [hR.pair_swap, hR.smul_left, hR.pair_swap z t]
  have hs4 (c : ℝ) (x y z t : S) : R x y z (c • t) = c * R x y z t := by
    rw [hR.anti_last, hs3, hR.anti_last x y t]
    ring
  have hd1 (x y z : S) : R x x y z = 0 := by
    have hh := hR.anti_first x x y z
    linarith
  have hd2 (x y z : S) : R x y z z = 0 := by
    have hh := hR.anti_last x y z z
    linarith
  have h1 : R e V V U = 0 := by
    rw [hR.pair_swap, hR.anti_last, hR.anti_first, hV]
    ring
  have h2 : R U e V U = 0 := by
    rw [hR.pair_swap, hR.anti_first, hU]
    ring
  have h3 : R U V e U = 0 := by rw [hR.anti_last, hU]; ring
  have h4 : R e V e U = -R e V U e := hR.anti_last _ _ _ _
  have h5 : R U e V e = -R e U V e := hR.anti_first _ _ _ _
  have h6 : R U e e U = R e U U e := by
    rw [hR.anti_first, hR.anti_last e U]
    ring
  simp only [sub_eq_add_neg, ← neg_smul, hR.add_left, hR.add_two, hR.add_three,
    hR.add_four, hR.smul_left, hs2, hs3, hs4, hd1, hd2, hV, h1, h2, h3,
    h4, h5, h6]
  ring

end IsAlgCurvForm

end DifferentialGeometry.Geometry.Curvature
