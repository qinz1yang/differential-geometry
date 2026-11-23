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
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Analysis.Complex.ConformalJacobian
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Analysis.Calculus.PolarJacobian
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff


namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

def compactOuterGerm (p : ℕ) (z : ℂ) : ℂ :=
  -(((7 / 2 - ‖z‖ ^ p / 2 : ℝ) : ℂ) * (conj z / ‖z‖) ^ p)

theorem compactOuterGerm_conj (p : ℕ) (z : ℂ) :
    compactOuterGerm p (conj z) = conj (compactOuterGerm p z) := by
  simp only [compactOuterGerm, Complex.norm_conj, Complex.conj_conj, map_neg, map_mul,
    Complex.conj_ofReal, map_pow, map_div₀]

theorem compactOuterGerm_eq_polar (p : ℕ) (α : ℝ) {u : ℂ} (hu : u ≠ 0) :
    compactOuterGerm p u = 0 + ((7 / 2 - ‖u‖ ^ p / 2 : ℝ) : ℂ) *
      exp (((Real.pi - p * (arg (u * exp (-((α : ℂ) * I))) + α) : ℝ) : ℂ) * I) := by
  rw [compactOuterGerm, conj_div_norm_eq hu α, ← Complex.exp_nat_mul, zero_add]
  rw [show (((Real.pi - p * (arg (u * exp (-((α : ℂ) * I))) + α) : ℝ) : ℂ) * I) =
      Real.pi * I + (p : ℂ) * -(((arg (u * exp (-((α : ℂ) * I))) + α : ℝ) : ℂ) * I) by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

theorem contDiffAt_compactOuterGerm (p : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (compactOuterGerm p) z := by
  have hn : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) z := contDiffAt_norm ℝ hz
  have hn0 : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have hc : ContDiff ℝ ∞ (fun u : ℂ => conj u) := conjCLE.contDiff
  have hof : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := ofRealCLM.contDiff
  have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (((7 / 2 - ‖u‖ ^ p / 2 : ℝ)) : ℂ)) z :=
    hof.contDiffAt.comp z (contDiffAt_const.sub ((hn.pow p).div_const 2))
  have h3 : ContDiffAt ℝ ∞ (fun u : ℂ => ((‖u‖⁻¹ : ℝ) : ℂ)) z :=
    hof.contDiffAt.comp z (hn.inv (norm_ne_zero_iff.2 hz))
  have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => conj u / (‖u‖ : ℂ)) z := by
    have e : (fun u : ℂ => conj u / (‖u‖ : ℂ)) = fun u => conj u * ((‖u‖⁻¹ : ℝ) : ℂ) := by
      funext u
      push_cast
      rw [div_eq_mul_inv]
    rw [e]
    exact hc.contDiffAt.mul h3
  exact (h1.mul (h2.pow p)).neg

theorem det_fderiv_compactOuterGerm_pos {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : z ≠ 0)
    (h7 : ‖z‖ ^ p < 7) : 0 < (fderiv ℝ (compactOuterGerm p) z).det := by
  set α := arg z with hα
  set r := ‖z‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 hz
  set Θ : ℂ → ℝ := fun u => Real.pi - p * (arg (u * exp (-((α : ℂ) * I))) + α) with hΘ
  set S : ℝ → ℝ := fun ρ => 7 / 2 - ρ ^ p / 2 with hS
  have hzr : z * exp (-((α : ℂ) * I)) = (r : ℂ) := by
    have h := norm_mul_exp_arg_mul_I z
    rw [← hα, ← hr] at h
    conv_lhs => rw [← h]
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hslit : z * exp (-((α : ℂ) * I)) ∈ slitPlane := by
    rw [hzr]
    exact ofReal_mem_slitPlane.2 hr0
  have hEq : (fun u => compactOuterGerm p u) =ᶠ[nhds z]
      fun u => 0 + (S ‖u‖ : ℂ) * exp ((Θ u : ℂ) * I) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with u hu
    exact compactOuterGerm_eq_polar p α hu
  have hfd : fderiv ℝ (compactOuterGerm p) z =
      fderiv ℝ (fun u => 0 + (S ‖u‖ : ℂ) * exp ((Θ u : ℂ) * I)) z := hEq.fderiv_eq
  have hSd : HasDerivAt S (-(p * r ^ (p - 1) / 2)) r := by
    have := ((hasDerivAt_pow p r).div_const 2).const_sub (7 / 2)
    simpa [hS, neg_div] using this
  have hρ : DifferentiableAt ℝ (fun u : ℂ => ‖u‖) z :=
    (contDiffAt_norm ℝ hz : ContDiffAt ℝ ∞ (fun u : ℂ => ‖u‖) z).differentiableAt (by simp)
  have hargd : DifferentiableAt ℝ (fun u : ℂ => arg (u * exp (-((α : ℂ) * I)))) z := by
    have h1 := (DifferentialGeometry.Topology.contDiffAt_arg_of_mem_slitPlane hslit).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun u : ℂ => u * exp (-((α : ℂ) * I))) z :=
      differentiableAt_id.mul_const _
    exact h1.comp z h2
  have hΘd : DifferentiableAt ℝ Θ z :=
    (differentiableAt_const _).sub ((hargd.add_const α).const_mul _)
  set γ : ℝ → ℂ := fun t => z * exp ((t : ℂ) * I) with hγ
  have hγd : HasDerivAt γ (z * I) 0 := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul z
    simpa [hγ] using h
  have hγ0 : γ 0 = z := by simp [hγ]
  have hργ : ∀ᶠ t in nhds (0 : ℝ), ‖γ t‖ = r := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [hγ, norm_mul, show (t : ℂ) * I = ((t : ℝ) : ℂ) * I from rfl, _root_.Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hargγ : ∀ᶠ t in nhds (0 : ℝ), arg (γ t * exp (-((α : ℂ) * I))) = t := by
    have hI : Set.Ioo (-Real.pi) Real.pi ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
    filter_upwards [hI] with t ht
    change arg (z * exp ((t : ℂ) * I) * exp (-((α : ℂ) * I))) = t
    rw [mul_right_comm, hzr, arg_real_mul _ hr0, Complex.exp_mul_I,
      arg_cos_add_sin_mul_I ⟨ht.1, ht.2.le⟩]
  have hΘγ : HasDerivAt (fun t => Θ (γ t)) (-(p : ℝ)) 0 := by
    have h : HasDerivAt (fun t : ℝ => Real.pi - p * (t + α)) (-(p : ℝ)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).add_const α).const_mul (p : ℝ)
      simpa using this.const_sub Real.pi
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hargγ] with t ht
    simp only [hΘ, ht]
  have hρN : HasDerivAt (fun t : ℝ => ‖z + t * z‖) r 0 := by
    have h : HasDerivAt (fun t : ℝ => (1 + t) * r) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const r
    refine h.congr_of_eventuallyEq ?_
    have hI : Set.Ioi (-1 : ℝ) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [hI] with t ht
    have ht' : 0 < 1 + t := by linarith [show -1 < t from ht]
    rw [show z + (t : ℂ) * z = ((1 + t : ℝ) : ℂ) * z by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
  have hΘN : HasDerivAt (fun t : ℝ => Θ (z + t * z)) 0 0 := by
    have h : HasDerivAt (fun _ : ℝ => Real.pi - p * (0 + α)) 0 0 := hasDerivAt_const _ _
    refine h.congr_of_eventuallyEq ?_
    have hI : Set.Ioi (-1 : ℝ) ∈ nhds (0 : ℝ) := Ioi_mem_nhds (by norm_num)
    filter_upwards [hI] with t ht
    have ht' : 0 < 1 + t := by linarith [show -1 < t from ht]
    simp only [hΘ]
    rw [show (z + (t : ℂ) * z) * exp (-((α : ℂ) * I)) = ((1 + t : ℝ) : ℂ) * (r : ℂ) by
      rw [← hzr]; push_cast; ring, arg_real_mul _ ht', arg_ofReal_of_nonneg hr0.le]
  have key := Analysis.det_fderiv_polar (c := 0) (S := S) (ρ := fun u : ℂ => ‖u‖) (Θ := Θ) (N := z)
    hSd hρ hΘd hγd hγ0 hργ hΘγ hρN hΘN
  rw [← hfd] at key
  have hcross : z.re * (z * I).im - (z * I).re * z.im = r ^ 2 := by
    rw [hr, ← Complex.normSq_eq_norm_sq, normSq_apply]
    simp only [mul_im, mul_re, I_re, I_im]
    ring
  rw [hcross] at key
  have hS0 : 0 < S r := by
    simp only [hS]
    linarith
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < S r * -(p * r ^ (p - 1) / 2) * -(p : ℝ) * r := by
    have : 0 < r ^ (p - 1) := pow_pos hr0 _
    have e : S r * -(p * r ^ (p - 1) / 2) * -(p : ℝ) * r = S r * (p * p * r ^ (p - 1) * r / 2) := by
      ring
    rw [e]
    positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have h' : 0 < (fderiv ℝ (compactOuterGerm p) z).det * r ^ 2 := by
    rw [key]
    exact hpos
  by_contra hneg
  nlinarith [not_lt.1 hneg]

theorem norm_compactOuterGerm {p : ℕ} {z : ℂ} (hz : z ≠ 0) (hm : ‖z‖ ^ p ≤ 7) :
    ‖compactOuterGerm p z‖ = 7 / 2 - ‖z‖ ^ p / 2 := by
  have hn : ‖conj z / ((‖z‖ : ℝ) : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 hz)]
  rw [compactOuterGerm, norm_neg, norm_mul, norm_pow, hn, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]

theorem outerGerm_ray {p : ℕ} {θ : ℝ} (hθ : θ * p = Real.pi) {a : ℝ} (ha : 0 < a) :
    compactOuterGerm p ((a : ℂ) * exp ((θ : ℂ) * I)) = ((7 / 2 - a ^ p / 2 : ℝ) : ℂ) := by
  have hn : ‖(a : ℂ) * exp ((θ : ℂ) * I)‖ = a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      _root_.Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc : conj (exp ((θ : ℂ) * I)) = exp (-((θ : ℂ) * I)) := by
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hq : conj ((a : ℂ) * exp ((θ : ℂ) * I)) / ((a : ℝ) : ℂ) = exp (-((θ : ℂ) * I)) := by
    rw [map_mul, Complex.conj_ofReal, hc, mul_div_right_comm, div_self (ofReal_ne_zero.2 ha.ne'),
      one_mul]
  have hp : exp (-((θ : ℂ) * I)) ^ p = -1 := by
    rw [← Complex.exp_nat_mul, show (p : ℂ) * -((θ : ℂ) * I) =
      -(((θ * p : ℝ) : ℂ) * I) by push_cast; ring, hθ, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [compactOuterGerm, hn, hq, hp]
  ring

theorem outerGerm_real (p : ℕ) {a : ℝ} (ha : 0 < a) :
    compactOuterGerm p (a : ℂ) = ((-(7 / 2 - a ^ p / 2) : ℝ) : ℂ) := by
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hq : conj (a : ℂ) / ((a : ℝ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal, div_self (ofReal_ne_zero.2 ha.ne')]
  rw [compactOuterGerm, hn, hq, one_pow, mul_one]
  push_cast
  ring

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable (σ : EuclidShape)

theorem germ_wallZero {a : ℝ} (ha : 0 < a) :
    compactOuterGerm σ.p₃ (a : ℂ) = ((-(7 / 2 - a ^ σ.p₃ / 2) : ℝ) : ℂ) := by
  have hn : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hq : conj (a : ℂ) / ((a : ℝ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal, div_self (ofReal_ne_zero.2 ha.ne')]
  rw [compactOuterGerm, hn, hq, one_pow, mul_one]
  push_cast
  ring

theorem germ_wallOne {a : ℝ} (ha : 0 < a) :
    compactOuterGerm σ.p₃ ((a : ℂ) * exp ((σ.θ₃ : ℂ) * I)) = ((7 / 2 - a ^ σ.p₃ / 2 : ℝ) : ℂ) := by
  have hn : ‖(a : ℂ) * exp ((σ.θ₃ : ℂ) * I)‖ = a := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      _root_.Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc : conj (exp ((σ.θ₃ : ℂ) * I)) = exp (-((σ.θ₃ : ℂ) * I)) := Geometry.Euclidean.EuclidShape.conj_exp_mul_I σ.θ₃
  have hq : conj ((a : ℂ) * exp ((σ.θ₃ : ℂ) * I)) / ((a : ℝ) : ℂ) =
      exp (-((σ.θ₃ : ℂ) * I)) := by
    rw [map_mul, Complex.conj_ofReal, hc, mul_div_right_comm, div_self (ofReal_ne_zero.2 ha.ne'),
      one_mul]
  have hp : exp (-((σ.θ₃ : ℂ) * I)) ^ σ.p₃ = -1 := by
    rw [← Complex.exp_nat_mul, show (σ.p₃ : ℂ) * -((σ.θ₃ : ℂ) * I) =
      -(((σ.θ₃ * σ.p₃ : ℝ) : ℂ) * I) by push_cast; ring, σ.θ₃_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  rw [compactOuterGerm, hn, hq, hp]
  ring

def apexOne (z : ℂ) : ℂ := 3 / 2 + σ.rotOne z ^ σ.p₁ / 2

def apexTwo (z : ℂ) : ℂ := -(3 / 2) + σ.rotTwo z ^ σ.p₂ / 2

theorem det_fderiv_apexOne_pos {z : ℂ} (hz : z ≠ σ.vertexOne) :
    0 < (fderiv ℝ σ.apexOne z).det := by
  have hd : HasDerivAt σ.apexOne
      ((σ.p₁ : ℂ) * σ.rotOne z ^ (σ.p₁ - 1) * -exp (-((σ.θ₃ : ℂ) * I)) / 2) z := by
    exact (((σ.hasDerivAt_rotOne z).pow σ.p₁).div_const 2).const_add (3 / 2)
  rw [det_fderiv_of_hasDerivAt hd]
  apply normSq_pos.2
  have hr : σ.rotOne z ≠ 0 := by
    intro h
    apply hz
    have : exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne) = 0 := neg_eq_zero.1 h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero _)
    · exact sub_eq_zero.1 h1
  have hp : (σ.p₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := σ.two_le_p₁; omega)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ hr))
    (neg_ne_zero.2 (Complex.exp_ne_zero _))) two_ne_zero

theorem det_fderiv_apexTwo_pos {z : ℂ} (hz : z ≠ σ.vertexTwo) :
    0 < (fderiv ℝ σ.apexTwo z).det := by
  have hd : HasDerivAt σ.apexTwo
      ((σ.p₂ : ℂ) * σ.rotTwo z ^ (σ.p₂ - 1) * -exp ((σ.θ₂ : ℂ) * I) / 2) z := by
    exact (((σ.hasDerivAt_rotTwo z).pow σ.p₂).div_const 2).const_add (-(3 / 2))
  rw [det_fderiv_of_hasDerivAt hd]
  apply normSq_pos.2
  have hr : σ.rotTwo z ≠ 0 := by
    intro h
    apply hz
    have : exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexTwo) = 0 := neg_eq_zero.1 h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero _)
    · exact sub_eq_zero.1 h1
  have hp : (σ.p₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := σ.two_le_p₂; omega)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ hr))
    (neg_ne_zero.2 (Complex.exp_ne_zero _))) two_ne_zero

theorem contDiff_apexOne : ContDiff ℝ ∞ σ.apexOne := by
  have h : ContDiff ℂ ∞ σ.apexOne := by
    unfold Geometry.Euclidean.EuclidShape.apexOne Geometry.Euclidean.EuclidShape.rotOne
    fun_prop
  exact h.restrict_scalars ℝ

theorem contDiff_apexTwo : ContDiff ℝ ∞ σ.apexTwo := by
  have h : ContDiff ℂ ∞ σ.apexTwo := by
    unfold Geometry.Euclidean.EuclidShape.apexTwo Geometry.Euclidean.EuclidShape.rotTwo
    fun_prop
  exact h.restrict_scalars ℝ

theorem contDiffAt_apexOne_and_det_fderiv_pos {z : ℂ} (hz : z ≠ σ.vertexOne) :
    ContDiffAt ℝ ∞ σ.apexOne z ∧ 0 < (fderiv ℝ σ.apexOne z).det :=
  ⟨σ.contDiff_apexOne.contDiffAt, σ.det_fderiv_apexOne_pos hz⟩

theorem contDiffAt_apexTwo_and_det_fderiv_pos {z : ℂ} (hz : z ≠ σ.vertexTwo) :
    ContDiffAt ℝ ∞ σ.apexTwo z ∧ 0 < (fderiv ℝ σ.apexTwo z).det :=
  ⟨σ.contDiff_apexTwo.contDiffAt, σ.det_fderiv_apexTwo_pos hz⟩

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

section

variable {σ}

theorem outerGerm_smul_vertexOne {t : ℝ} (ht : 0 < t) :
    compactOuterGerm σ.p₃ ((t : ℂ) * σ.vertexOne) =
      ((7 / 2 - ‖(t : ℂ) * σ.vertexOne‖ ^ σ.p₃ / 2 : ℝ) : ℂ) := by
  have hpos : 0 < t * Real.sin σ.θ₂ := mul_pos ht σ.sin_θ₂_pos
  have hz : (t : ℂ) * σ.vertexOne = ((t * Real.sin σ.θ₂ : ℝ) : ℂ) * exp ((σ.θ₃ : ℂ) * I) := by
    rw [Geometry.Euclidean.EuclidShape.vertexOne]; push_cast; ring
  have hn : ‖(t : ℂ) * σ.vertexOne‖ = t * Real.sin σ.θ₂ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hc : conj ((t : ℂ) * σ.vertexOne) / ‖(t : ℂ) * σ.vertexOne‖ = exp (-((σ.θ₃ : ℂ) * I)) := by
    rw [hn, hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hne : ((t * Real.sin σ.θ₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_div_cancel_left₀ _ hne]
    congr 1
    simp [map_mul, conj_ofReal, conj_I]
  have hp : exp (-((σ.θ₃ : ℂ) * I)) ^ σ.p₃ = -1 := by
    rw [← Complex.exp_nat_mul, show (σ.p₃ : ℂ) * -((σ.θ₃ : ℂ) * I) =
      -(((σ.θ₃ * σ.p₃ : ℝ) : ℂ) * I) by push_cast; ring, σ.θ₃_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  unfold compactOuterGerm
  rw [hc, hp]
  ring

theorem outerGerm_smul_vertexTwo {t : ℝ} (ht : 0 < t) :
    compactOuterGerm σ.p₃ ((t : ℂ) * σ.vertexTwo) =
      -((7 / 2 - ‖(t : ℂ) * σ.vertexTwo‖ ^ σ.p₃ / 2 : ℝ) : ℂ) := by
  have hpos : 0 < t * Real.sin σ.θ₁ := mul_pos ht σ.sin_θ₁_pos
  have hz : (t : ℂ) * σ.vertexTwo = ((t * Real.sin σ.θ₁ : ℝ) : ℂ) := by
    rw [Geometry.Euclidean.EuclidShape.vertexTwo]; push_cast; ring
  have hc : conj ((t : ℂ) * σ.vertexTwo) / ‖(t : ℂ) * σ.vertexTwo‖ = 1 := by
    rw [hz, Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact div_self (by exact_mod_cast hpos.ne')
  unfold compactOuterGerm
  rw [hc, one_pow, mul_one]

end

def canon : Fin 3 → ℂ → ℝ
  | 0 => fun z => ‖z - σ.vertexOne‖ - σ.radOne
  | 1 => fun z => ‖z - σ.vertexTwo‖ - σ.radTwo
  | 2 => fun z => ‖z‖ - σ.radThree

theorem canon_ge (j : Fin 3) (z : ℂ) : -1 < σ.canon j z := by
  fin_cases j
  · change -1 < ‖z - σ.vertexOne‖ - σ.radOne
    linarith [norm_nonneg (z - σ.vertexOne), σ.radOne_lt_one]
  · change -1 < ‖z - σ.vertexTwo‖ - σ.radTwo
    linarith [norm_nonneg (z - σ.vertexTwo), σ.radTwo_lt_one]
  · change -1 < ‖z‖ - σ.radThree
    linarith [norm_nonneg z, σ.radThree_lt_one]

theorem canon_lt_of_mem (j : Fin 3) {z : ℂ} (hz : z ∈ σ.triangle) : σ.canon j z < 1 := by
  fin_cases j
  · change ‖z - σ.vertexOne‖ - σ.radOne < 1
    linarith [σ.norm_sub_vertexOne_le hz, σ.radOne_pos]
  · change ‖z - σ.vertexTwo‖ - σ.radTwo < 1
    linarith [σ.norm_sub_vertexTwo_le hz, σ.radTwo_pos]
  · change ‖z‖ - σ.radThree < 1
    linarith [σ.norm_le_one_of_mem hz, σ.radThree_pos]

theorem canon_le_of_norm (j : Fin 3) {z : ℂ} (hz : ‖z‖ < 2) : σ.canon j z < 3 := by
  have h1 : ‖σ.vertexOne‖ ≤ 1 := by rw [Geometry.Euclidean.EuclidShape.norm_vertexOne]; exact _root_.Real.sin_le_one _
  have h2 : ‖σ.vertexTwo‖ ≤ 1 := by rw [Geometry.Euclidean.EuclidShape.norm_vertexTwo]; exact _root_.Real.sin_le_one _
  fin_cases j
  · change ‖z - σ.vertexOne‖ - σ.radOne < 3
    linarith [norm_sub_le z σ.vertexOne, σ.radOne_pos]
  · change ‖z - σ.vertexTwo‖ - σ.radTwo < 3
    linarith [norm_sub_le z σ.vertexTwo, σ.radTwo_pos]
  · change ‖z‖ - σ.radThree < 3
    linarith [σ.radThree_pos]

theorem canon_two_sub_canon_zero_le (z : ℂ) : σ.canon 2 z - σ.canon 0 z ≤ 2 := by
  change ‖z‖ - σ.radThree - (‖z - σ.vertexOne‖ - σ.radOne) ≤ 2
  have h := norm_le_norm_add_norm_sub' z σ.vertexOne
  have h1 : ‖σ.vertexOne‖ ≤ 1 := by rw [Geometry.Euclidean.EuclidShape.norm_vertexOne]; exact _root_.Real.sin_le_one _
  have := σ.radOne_lt_one
  have := σ.radThree_pos
  have h3 : ‖z‖ ≤ ‖σ.vertexOne‖ + ‖z - σ.vertexOne‖ := by
    have := norm_add_le σ.vertexOne (z - σ.vertexOne)
    rwa [add_sub_cancel] at this
  linarith

theorem canon_two_sub_canon_one_le (z : ℂ) : σ.canon 2 z - σ.canon 1 z ≤ 2 := by
  change ‖z‖ - σ.radThree - (‖z - σ.vertexTwo‖ - σ.radTwo) ≤ 2
  have h1 : ‖σ.vertexTwo‖ ≤ 1 := by rw [Geometry.Euclidean.EuclidShape.norm_vertexTwo]; exact _root_.Real.sin_le_one _
  have := σ.radTwo_lt_one
  have := σ.radThree_pos
  have h3 : ‖z‖ ≤ ‖σ.vertexTwo‖ + ‖z - σ.vertexTwo‖ := by
    have := norm_add_le σ.vertexTwo (z - σ.vertexTwo)
    rwa [add_sub_cancel] at this
  linarith

theorem abs_canon_zero_sub_canon_one_le (z : ℂ) : |σ.canon 0 z - σ.canon 1 z| ≤ 2 := by
  change |‖z - σ.vertexOne‖ - σ.radOne - (‖z - σ.vertexTwo‖ - σ.radTwo)| ≤ 2
  have h := abs_norm_sub_norm_le (z - σ.vertexOne) (z - σ.vertexTwo)
  have e : z - σ.vertexOne - (z - σ.vertexTwo) = σ.vertexTwo - σ.vertexOne := by ring
  have hn : ‖σ.vertexTwo - σ.vertexOne‖ = Real.sin σ.θ₃ := by
    rw [← norm_neg, neg_sub, Geometry.Euclidean.EuclidShape.norm_vertexOne_sub_vertexTwo]
  rw [e, hn] at h
  have := _root_.Real.sin_le_one σ.θ₃
  have := σ.radOne_lt_one
  have := σ.radTwo_lt_one
  have := σ.radOne_pos
  have := σ.radTwo_pos
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem canon_zero_refl (i : Fin 3) (z : ℂ) (h : σ.wallSide i σ.vertexOne = 0) :
    σ.canon 0 (σ.refl i z) = σ.canon 0 z := by
  change ‖σ.refl i z - σ.vertexOne‖ - σ.radOne = ‖z - σ.vertexOne‖ - σ.radOne
  rw [σ.norm_refl_sub i z _ h]

theorem canon_one_refl (i : Fin 3) (z : ℂ) (h : σ.wallSide i σ.vertexTwo = 0) :
    σ.canon 1 (σ.refl i z) = σ.canon 1 z := by
  change ‖σ.refl i z - σ.vertexTwo‖ - σ.radTwo = ‖z - σ.vertexTwo‖ - σ.radTwo
  rw [σ.norm_refl_sub i z _ h]

theorem canon_two_refl (i : Fin 3) (z : ℂ) (h : σ.wallSide i 0 = 0) :
    σ.canon 2 (σ.refl i z) = σ.canon 2 z := by
  change ‖σ.refl i z‖ - σ.radThree = ‖z‖ - σ.radThree
  have h' := σ.norm_refl_sub i z _ h
  rw [sub_zero, sub_zero] at h'
  rw [h']

theorem contDiffAt_canon_zero {z : ℂ} (h : z ≠ σ.vertexOne) :
    ContDiffAt ℝ ∞ (σ.canon 0) z := by
  change ContDiffAt ℝ ∞ (fun u => ‖u - σ.vertexOne‖ - σ.radOne) z
  exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h)).sub contDiffAt_const

theorem contDiffAt_canon_one {z : ℂ} (h : z ≠ σ.vertexTwo) :
    ContDiffAt ℝ ∞ (σ.canon 1) z := by
  change ContDiffAt ℝ ∞ (fun u => ‖u - σ.vertexTwo‖ - σ.radTwo) z
  exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 h)).sub contDiffAt_const

theorem contDiffAt_canon_two {z : ℂ} (h : z ≠ 0) : ContDiffAt ℝ ∞ (σ.canon 2) z := by
  change ContDiffAt ℝ ∞ (fun u => ‖u‖ - σ.radThree) z
  exact (contDiffAt_norm ℝ h).sub contDiffAt_const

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
