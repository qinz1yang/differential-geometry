module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.Complex.Trigonometric
public import DifferentialGeometry.Analysis.Real.Reciprocal
public import DifferentialGeometry.Geometry.Curvature.IndexFormPointwiseGE
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate


namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def compactOuterGerm (p : ℕ) (z : ℂ) : ℂ :=
  -(((7 / 2 - ‖z‖ ^ p / 2 : ℝ) : ℂ) * (conj z / ‖z‖) ^ p)

theorem compactOuterGerm_conj (p : ℕ) (z : ℂ) :
    compactOuterGerm p (conj z) = conj (compactOuterGerm p z) := by
  simp only [compactOuterGerm, Complex.norm_conj, Complex.conj_conj, map_neg, map_mul,
    Complex.conj_ofReal, map_pow, map_div₀]

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable (σ : EuclidShape)

def apexOne (z : ℂ) : ℂ := 3 / 2 + σ.rotOne z ^ σ.p₁ / 2

def apexTwo (z : ℂ) : ℂ := -(3 / 2) + σ.rotTwo z ^ σ.p₂ / 2

theorem apexOne_refl_one (z : ℂ) : σ.apexOne (σ.refl 1 z) = conj (σ.apexOne z) := by
  simp only [apexOne, rotOne_refl_one, map_add, map_div₀, map_pow, map_ofNat]

theorem apexOne_refl_two (z : ℂ) : σ.apexOne (σ.refl 2 z) = conj (σ.apexOne z) := by
  simp only [apexOne, rotOne_refl_two, mul_pow, _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exp_pow_eq_one σ.θ₁_mul, one_mul, map_add,
    map_div₀, map_pow, map_ofNat]

theorem apexTwo_refl_two (z : ℂ) : σ.apexTwo (σ.refl 2 z) = conj (σ.apexTwo z) := by
  simp only [apexTwo, rotTwo_refl_two, map_add, map_div₀, map_pow, map_ofNat, map_neg]

theorem apexTwo_refl_zero (z : ℂ) : σ.apexTwo (σ.refl 0 z) = conj (σ.apexTwo z) := by
  simp only [apexTwo, rotTwo_refl_zero, mul_pow, _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.exp_pow_eq_one σ.θ₂_mul, one_mul, map_add,
    map_div₀, map_pow, map_ofNat, map_neg]

theorem outerGerm_refl_zero (z : ℂ) :
    compactOuterGerm σ.p₃ (σ.refl 0 z) = conj (compactOuterGerm σ.p₃ z) :=
  compactOuterGerm_conj σ.p₃ z

theorem outerGerm_refl_one (z : ℂ) :
    compactOuterGerm σ.p₃ (σ.refl 1 z) = conj (compactOuterGerm σ.p₃ z) := by
  have hn : ‖σ.refl 1 z‖ = ‖z‖ := by
    have := σ.norm_refl_sub 1 z 0 σ.wallSide_one_zero
    simpa using this
  rw [compactOuterGerm, hn, ← compactOuterGerm_conj]
  change -(((7 / 2 - ‖z‖ ^ σ.p₃ / 2 : ℝ) : ℂ) * (conj (exp (2 * (σ.θ₃ : ℂ) * I) * conj z) /
    ‖z‖) ^ σ.p₃) = compactOuterGerm σ.p₃ (conj z)
  rw [exp_two_mul_conj, mul_div_assoc, mul_pow, show exp (-(2 * (σ.θ₃ : ℂ) * I)) ^ σ.p₃ = 1 by
    rw [show -(2 * (σ.θ₃ : ℂ) * I) = 2 * ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
      ← Complex.exp_nat_mul, show (σ.p₃ : ℂ) * (2 * ((-σ.θ₃ : ℝ) : ℂ) * I) =
      -(2 * ((σ.θ₃ * σ.p₃ : ℝ) : ℂ) * I) by push_cast; ring, σ.θ₃_mul, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one], one_mul, compactOuterGerm, Complex.norm_conj,
    Complex.conj_conj]

def canon : Fin 3 → ℂ → ℝ
  | 0 => fun z => ‖z - σ.vertexOne‖ - σ.radOne
  | 1 => fun z => ‖z - σ.vertexTwo‖ - σ.radTwo
  | 2 => fun z => ‖z‖ - σ.radThree


def cofZeroThree (z : ℂ) : ℝ :=
  1 / (‖z‖ + z.re) + 1 / (‖z - σ.vertexTwo‖ + (Real.sin σ.θ₁ - z.re))

def cofOneThree (z : ℂ) : ℝ :=
  1 / (‖z‖ + (exp (-((σ.θ₃ : ℂ) * I)) * z).re) +
    1 / (‖z - σ.vertexOne‖ + (Real.sin σ.θ₂ - (exp (-((σ.θ₃ : ℂ) * I)) * z).re))

def cofOneTwo (z : ℂ) : ℝ :=
  1 / (‖z - σ.vertexTwo‖ + (σ.rotTwo z).re) +
    1 / (‖z - σ.vertexOne‖ + (Real.sin σ.θ₃ - (σ.rotTwo z).re))


theorem canon_add_canon_zero_three {z : ℂ} (h1 : 0 < ‖z‖ + z.re)
    (h2 : 0 < ‖z - σ.vertexTwo‖ + (Real.sin σ.θ₁ - z.re)) :
    σ.canon 1 z + σ.canon 2 z = σ.wallSide 0 z ^ 2 * σ.cofZeroThree z := by
  have hs := σ.radTwo_add_radThree
  have e : σ.canon 1 z + σ.canon 2 z = ‖z‖ + ‖z - σ.vertexTwo‖ - Real.sin σ.θ₁ := by
    change ‖z - σ.vertexTwo‖ - σ.radTwo + (‖z‖ - σ.radThree) = _
    linarith
  rw [e, cofZeroThree]
  refine segment_identity (DifferentialGeometry.Geometry.sq_norm_complex z) ?_ h1 h2
  rw [DifferentialGeometry.Geometry.sq_norm_complex, sub_re, sub_im, vertexTwo, ofReal_re, ofReal_im, sub_zero]
  rfl

theorem canon_add_canon_one_three {z : ℂ} (h1 : 0 < ‖z‖ + (exp (-((σ.θ₃ : ℂ) * I)) * z).re)
    (h2 : 0 < ‖z - σ.vertexOne‖ + (Real.sin σ.θ₂ - (exp (-((σ.θ₃ : ℂ) * I)) * z).re)) :
    σ.canon 0 z + σ.canon 2 z = σ.wallSide 1 z ^ 2 * σ.cofOneThree z := by
  have hs := σ.radOne_add_radThree
  set ζ := exp (-((σ.θ₃ : ℂ) * I)) * z with hζ
  have hu : ‖exp (-((σ.θ₃ : ℂ) * I))‖ = 1 := by
    rw [show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hnz : ‖ζ‖ = ‖z‖ := by rw [hζ, norm_mul, hu, one_mul]
  have hv : exp (-((σ.θ₃ : ℂ) * I)) * σ.vertexOne = (Real.sin σ.θ₂ : ℂ) := by
    rw [vertexOne, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hnv : ‖ζ - (Real.sin σ.θ₂ : ℂ)‖ = ‖z - σ.vertexOne‖ := by
    rw [hζ, ← hv, ← mul_sub, norm_mul, hu, one_mul]
  have e : σ.canon 0 z + σ.canon 2 z = ‖z‖ + ‖z - σ.vertexOne‖ - Real.sin σ.θ₂ := by
    change ‖z - σ.vertexOne‖ - σ.radOne + (‖z‖ - σ.radThree) = _
    linarith
  have hw : σ.wallSide 1 z ^ 2 = ζ.im ^ 2 := by
    rw [wallSide_one_eq_rotThree, neg_sq]
  rw [e, cofOneThree, hw]
  refine segment_identity ?_ ?_ h1 h2
  · rw [← hnz, DifferentialGeometry.Geometry.sq_norm_complex]
  · rw [← hnv, DifferentialGeometry.Geometry.sq_norm_complex, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]

theorem canon_add_canon_one_two {z : ℂ} (h1 : 0 < ‖z - σ.vertexTwo‖ + (σ.rotTwo z).re)
    (h2 : 0 < ‖z - σ.vertexOne‖ + (Real.sin σ.θ₃ - (σ.rotTwo z).re)) :
    σ.canon 0 z + σ.canon 1 z = σ.wallSide 2 z ^ 2 * σ.cofOneTwo z := by
  have hs := σ.radOne_add_radTwo
  have hu : ‖exp ((σ.θ₂ : ℂ) * I)‖ = 1 := norm_exp_ofReal_mul_I _
  have hn2 : ‖σ.rotTwo z‖ = ‖z - σ.vertexTwo‖ := by rw [rotTwo, norm_neg, norm_mul, hu, one_mul]
  have hn1 : ‖σ.rotTwo z - (Real.sin σ.θ₃ : ℂ)‖ = ‖z - σ.vertexOne‖ := by
    have : σ.rotTwo z - (Real.sin σ.θ₃ : ℂ) = -(exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexOne)) := by
      have h := σ.rotTwo_eq_rotOne z
      have hm := σ.vertexTwo_sub_vertexOne
      rw [rotTwo, show z - σ.vertexTwo = (z - σ.vertexOne) - (σ.vertexTwo - σ.vertexOne) by ring,
        hm, mul_sub, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      ring
    rw [this, norm_neg, norm_mul, hu, one_mul]
  have e : σ.canon 0 z + σ.canon 1 z = ‖z - σ.vertexTwo‖ + ‖z - σ.vertexOne‖ - Real.sin σ.θ₃ := by
    change ‖z - σ.vertexOne‖ - σ.radOne + (‖z - σ.vertexTwo‖ - σ.radTwo) = _
    linarith
  rw [e, cofOneTwo]
  refine segment_identity ?_ ?_ h1 h2
  · rw [← hn2, DifferentialGeometry.Geometry.sq_norm_complex]
    rfl
  · rw [← hn1, DifferentialGeometry.Geometry.sq_norm_complex, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    rfl


theorem cof_pos_zero_three_left {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) :
    0 < ‖z‖ + z.re := pos_aux (norm_pos_iff.2 h0) (σ.re_mem hz).1

theorem cof_pos_zero_three_right {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ σ.vertexTwo) :
    0 < ‖z - σ.vertexTwo‖ + (Real.sin σ.θ₁ - z.re) :=
  pos_aux (norm_pos_iff.2 (sub_ne_zero.2 h0)) (by linarith [(σ.re_mem hz).2])

theorem cof_pos_one_three_left {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ 0) :
    0 < ‖z‖ + (exp (-((σ.θ₃ : ℂ) * I)) * z).re :=
  pos_aux (norm_pos_iff.2 h0) (σ.re_rotThree_mem hz).1

theorem cof_pos_one_three_right {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ σ.vertexOne) :
    0 < ‖z - σ.vertexOne‖ + (Real.sin σ.θ₂ - (exp (-((σ.θ₃ : ℂ) * I)) * z).re) :=
  pos_aux (norm_pos_iff.2 (sub_ne_zero.2 h0)) (by linarith [(σ.re_rotThree_mem hz).2])

theorem cof_pos_one_two_left {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ σ.vertexTwo) :
    0 < ‖z - σ.vertexTwo‖ + (σ.rotTwo z).re :=
  pos_aux (norm_pos_iff.2 (sub_ne_zero.2 h0)) (σ.re_rotTwo_mem hz).1

theorem cof_pos_one_two_right {z : ℂ} (hz : z ∈ σ.triangle) (h0 : z ≠ σ.vertexOne) :
    0 < ‖z - σ.vertexOne‖ + (Real.sin σ.θ₃ - (σ.rotTwo z).re) :=
  pos_aux (norm_pos_iff.2 (sub_ne_zero.2 h0)) (by linarith [(σ.re_rotTwo_mem hz).2])

end DifferentialGeometry.Geometry.Euclidean.EuclidShape
