module

public import DifferentialGeometry.Analysis.Complex.StereographicRotation
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ComplexConjugate ContDiff

namespace Complex

theorem contDiffAt_sphMoeb {a z : ℂ} (h : 1 + conj a * z ≠ 0) :
    ContDiffAt ℝ ∞ (sphMoeb a) z := by
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => w - a) z := contDiffAt_id.sub contDiffAt_const
  have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => 1 + conj a * w) z :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  exact (h1.div h2 h).restrict_scalars ℝ

theorem one_add_real_mul_ne_sph {t : ℝ} {ζ : ℂ} (h : 0 < 1 + t * ζ.re) :
    (1 : ℂ) + t * ζ ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at this
  linarith

theorem contDiffAt_norm_sphMoeb_ofReal {t : ℝ} {ζ : ℂ} (h2 : 0 < 1 + t * ζ.re)
    (hne : sphMoeb t ζ ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => ‖sphMoeb t w‖) ζ :=
  (contDiffAt_sphMoeb (by rw [Complex.conj_ofReal]; exact one_add_real_mul_ne_sph h2)).norm ℝ hne

end Complex
