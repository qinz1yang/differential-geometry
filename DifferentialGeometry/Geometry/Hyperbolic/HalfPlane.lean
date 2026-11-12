module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace HypFold

def hpForm (α : ℝ) (u z : ℂ) : ℝ := α * (1 + normSq z) + (u * z).re

end HypFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.ThreeManifold.Seifert.HypFold

theorem halfPlaneForm_mobInv (α : ℝ) (u : ℂ) {p Z : ℂ} (hD : 1 + conj p * Z ≠ 0) :
    hpForm α u ((Z + p) / (1 + conj p * Z)) * normSq (1 + conj p * Z) =
      hpForm (hpForm α u p) (4 * α * conj p + u + conj u * conj p ^ 2) Z := by
  set D := 1 + conj p * Z with hDdef
  have hz : ((Z + p) / D) * D = Z + p := by
    rw [div_mul_cancel₀ _ hD]
  have e1 : normSq ((Z + p) / D) * normSq D = normSq (Z + p) := by
    rw [← normSq_mul, hz]
  have e2 : (u * ((Z + p) / D)).re * normSq D = (u * (Z + p) * conj D).re := by
    rw [← re_mul_ofReal, ← Complex.mul_conj]
    congr 1
    field_simp [hD]
  have e3 : hpForm α u ((Z + p) / D) * normSq D =
      α * (normSq D + normSq (Z + p)) + (u * (Z + p) * conj D).re := by
    rw [hpForm, add_mul, ← e2, ← e1]
    ring
  rw [e3, hDdef, hpForm, hpForm]
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, one_re, one_im,
    pow_two, re_ofNat, im_ofNat, ofReal_re, ofReal_im]
  ring

end DifferentialGeometry.Geometry.Hyperbolic
