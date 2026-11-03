module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Module.Defs

@[expose] public section

namespace DifferentialGeometry.Geometry.Affine

def lineAffineAlignment (s c : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let A := lineAffineAlignment s c n
    (A.1 * s n, A.2 - A.1 * s n * c n)

def signedAffineComp {R : Type*} [CommRing R] (s c : ℕ → R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 =>
    let A := signedAffineComp s c n
    (A.1 * s n, A.2 - A.1 * s n * c n)

theorem signedAffineComp_eq_lineAffineAlignment (s c : ℕ → ℝ) :
    signedAffineComp s c = lineAffineAlignment s c := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => simp only [signedAffineComp, lineAffineAlignment, ih]

theorem signedAffineComp_succ {R : Type*} [CommRing R] (s c : ℕ → R) (n : ℕ) :
    signedAffineComp s c (n + 1) =
      ((signedAffineComp s c n).1 * s n,
        (signedAffineComp s c n).2 - (signedAffineComp s c n).1 * s n * c n) := rfl

theorem signedAffineComp_transition_error {R : Type*} [CommRing R]
    (s c : ℕ → R) (n : ℕ) (hs : s n * s n = 1) (x y : R) :
    (signedAffineComp s c (n + 1)).1 * y + (signedAffineComp s c (n + 1)).2 -
      ((signedAffineComp s c n).1 * x + (signedAffineComp s c n).2) =
      (signedAffineComp s c (n + 1)).1 * (y - (s n * x + c n)) := by
  simp only [signedAffineComp]
  ring_nf
  rw [show s n ^ 2 = 1 by simpa [pow_two] using hs]
  ring

theorem signedAffineComp_smul_eq {R M : Type*} [CommRing R] [AddCommMonoid M]
    [Module R M] (s c : ℕ → R) (n : ℕ) (hs : s n * s n = 1) (v w : M)
    (hw : w = s n • v) :
    (signedAffineComp s c (n + 1)).1 • w = (signedAffineComp s c n).1 • v := by
  rw [signedAffineComp_succ, hw, smul_smul]
  change ((signedAffineComp s c n).1 * s n * s n) • v = _
  rw [mul_assoc, hs, mul_one]

theorem lineAffineAlignment_sign (s c : ℕ → ℝ)
    (hs : ∀ n, s n = 1 ∨ s n = -1) (n : ℕ) :
    (lineAffineAlignment s c n).1 = 1 ∨ (lineAffineAlignment s c n).1 = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with ih | ih <;> rcases hs n with hn | hn <;>
      simp [lineAffineAlignment, ih, hn]

theorem lineAffineAlignment_transition_error (s c : ℕ → ℝ) (n : ℕ)
    (hs : (s n) ^ 2 = 1) (x y : ℝ) :
    ((lineAffineAlignment s c (n + 1)).1 * y + (lineAffineAlignment s c (n + 1)).2) -
      ((lineAffineAlignment s c n).1 * x + (lineAffineAlignment s c n).2) =
      (lineAffineAlignment s c (n + 1)).1 * (y - (s n * x + c n)) := by
  have hs' : s n * s n = 1 := by simpa [pow_two] using hs
  simpa only [signedAffineComp_eq_lineAffineAlignment] using
    signedAffineComp_transition_error s c n hs' x y

theorem abs_lineAffineAlignment_transition_error (s c : ℕ → ℝ)
    (hs : ∀ n, s n = 1 ∨ s n = -1) (n : ℕ) (x y : ℝ) :
    |((lineAffineAlignment s c (n + 1)).1 * y + (lineAffineAlignment s c (n + 1)).2) -
      ((lineAffineAlignment s c n).1 * x + (lineAffineAlignment s c n).2)| =
      |y - (s n * x + c n)| := by
  have hs' : (s n) ^ 2 = 1 := by rcases hs n with h | h <;> simp [h]
  rw [lineAffineAlignment_transition_error s c n hs', abs_mul]
  rcases lineAffineAlignment_sign s c hs (n + 1) with h | h <;> simp [h]

end DifferentialGeometry.Geometry.Affine
