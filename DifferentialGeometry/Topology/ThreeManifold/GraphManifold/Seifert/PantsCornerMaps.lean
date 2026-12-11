module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Complex.Trigonometric
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBridges

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsCornerMaps

def foldTau (y : ℝ) : ℝ := Real.smoothTransition ((y - 12 / 25) / (1 / 100))

def foldRho (y : ℝ) : ℝ :=
  (1 - foldTau y) * PantsBridges.bridgeRho y + foldTau y * (3 - 1 / (50 * (1 + 4 * y ^ 2)))

def foldNu (x : ℝ) : ℝ := Real.smoothTransition ((x - 23 / 100) / (1 / 25))

def foldMu (t : ℝ) : ℝ := Real.smoothTransition ((-(31 / 100) - t) / (1 / 25))

def angleInf (x y : ℝ) : ℝ :=
  (1 - foldNu x) * PantsBridges.angleZero x y + foldNu x * (Real.pi - PantsBridges.angleZero (1 / 2 - x) y)

def angleHole (x y : ℝ) : ℝ :=
  (1 - foldMu (PantsBridges.holeX x y)) * PantsBridges.angleZeroHole x y + foldMu (PantsBridges.holeX x y) * PantsBridges.angleTwoHole x y

def cornerInf (z : ℂ) : ℂ :=
  (foldRho z.im : ℂ) * Complex.exp (Complex.I * (angleInf z.re z.im : ℂ))

def cornerZero (z : ℂ) : ℂ :=
  3 / 2 + (PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) : ℂ) *
    Complex.exp (Complex.I * (angleHole z.re z.im : ℂ))

def foldMirror (z : ℂ) : ℂ := 1 / 2 - (starRingEnd ℂ) z

def cornerHalf (z : ℂ) : ℂ := -(starRingEnd ℂ) (cornerZero (foldMirror z))

def foldLens (z : ℂ) : Prop :=
  PantsBridges.wallTwo z.re z.im < 1 / 25 ∧ Complex.normSq z < 1 / 4 ∧ Complex.normSq (z - 1 / 2) < 1 / 4

open Classical in
def foldMap (z : ℂ) : ℂ :=
  if 3 / 5 < PantsBridges.heightOne z.re z.im then cornerZero z
  else if 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im then cornerHalf z
  else if foldLens z then PantsBridges.bridgeTwo z
  else cornerInf z

def foldCenter : ℂ := ⟨1 / 4, 37 / 100⟩

theorem foldMirror_re (z : ℂ) : (foldMirror z).re = 1 / 2 - z.re := by
  simp [foldMirror]

theorem foldMirror_im (z : ℂ) : (foldMirror z).im = z.im := by
  simp [foldMirror]

theorem foldMirror_foldMirror (z : ℂ) : foldMirror (foldMirror z) = z := by
  apply Complex.ext <;> simp [foldMirror_re, foldMirror_im]

theorem foldMap_of_heightOne {z : ℂ} (h : 3 / 5 < PantsBridges.heightOne z.re z.im) :
    foldMap z = cornerZero z := by
  simp only [foldMap, h, ↓reduceIte]

theorem foldMap_of_heightHalf {z : ℂ} (h0 : ¬ 3 / 5 < PantsBridges.heightOne z.re z.im)
    (h : 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im) : foldMap z = cornerHalf z := by
  simp only [foldMap, h0, h, ↓reduceIte]

theorem foldMap_of_lens {z : ℂ} (h0 : ¬ 3 / 5 < PantsBridges.heightOne z.re z.im)
    (h1 : ¬ 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im) (h : foldLens z) :
    foldMap z = PantsBridges.bridgeTwo z := by
  simp only [foldMap, h0, h1, h, ↓reduceIte]

theorem foldMap_of_not_lens {z : ℂ} (h0 : ¬ 3 / 5 < PantsBridges.heightOne z.re z.im)
    (h1 : ¬ 3 / 5 < PantsBridges.heightOne (1 / 2 - z.re) z.im) (h : ¬ foldLens z) :
    foldMap z = cornerInf z := by
  simp only [foldMap, h0, h1, h, ↓reduceIte]

theorem polar_partials_det (ρ ρ' a b A : ℝ) :
    ((ρ : ℂ) * a * Complex.I * Complex.exp (Complex.I * A)).re *
        ((((ρ' : ℂ) + Complex.I * ρ * b) * Complex.exp (Complex.I * A))).im -
      ((((ρ' : ℂ) + Complex.I * ρ * b) * Complex.exp (Complex.I * A))).re *
        ((ρ : ℂ) * a * Complex.I * Complex.exp (Complex.I * A)).im = -(ρ * ρ' * a) := by
  have he : Complex.exp (Complex.I * A) = ⟨Real.cos A, Real.sin A⟩ := by
    rw [mul_comm, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have hcs := Real.cos_sq_add_sin_sq A
  linear_combination (-(ρ * ρ' * a)) * hcs

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsCornerMaps
