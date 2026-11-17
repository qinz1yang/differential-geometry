module

public import DifferentialGeometry.Geometry.Hyperbolic.CanonicalCoordinates
public import DifferentialGeometry.Geometry.Hyperbolic.TriangleTrig
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypDisc
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypTrig
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldGenericShape
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphTriangle
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace HypFold

open DifferentialGeometry.Geometry.Hyperbolic

variable (σ : CompactShape)

theorem p_pos_aux {p : ℕ} (hp : 2 ≤ p) : (0 : ℝ) < p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

variable {σ}

theorem sum_inv_lt (h : σ.curv = .hyperbolic) : (1 / σ.p₁ + 1 / σ.p₂ + 1 / σ.p₃ : ℝ) < 1 := by
  rcases σ.angle_cond with ⟨-, hs⟩ | ⟨h', -⟩ | ⟨h', -⟩
  · exact hs
  · rw [h] at h'
    exact absurd h' (by decide)
  · rw [h] at h'
    exact absurd h' (by decide)

section Hyp

variable (h : σ.curv = .hyperbolic)
include h

theorem sideOneThree_eq : σ.sideTanOne = hTan σ.θ₁ σ.θ₃ σ.θ₂ := by
  rw [CompactShape.sideTanOne, σ.sideTan_of_hyp h]
  exact sqrt_sideCos_eq (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem sideTwoThree_eq : σ.sideTanTwo = hTan σ.θ₂ σ.θ₃ σ.θ₁ := by
  rw [CompactShape.sideTanTwo, σ.sideTan_of_hyp h]
  exact sqrt_sideCos_eq (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem sideOneTwo_eq : σ.sphTOneTwo = hTan σ.θ₁ σ.θ₂ σ.θ₃ := by
  rw [CompactShape.sphTOneTwo, σ.sideTan_of_hyp h]
  exact sqrt_sideCos_eq (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ)
    (σ.θ_sum_of_hyp h)

theorem sideOneThree_pos : 0 < σ.sideTanOne := by
  rw [sideOneThree_eq h]
  exact hTan_pos (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem sideTwoThree_pos : 0 < σ.sideTanTwo := by
  rw [sideTwoThree_eq h]
  exact hTan_pos (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem sideOneTwo_pos : 0 < σ.sphTOneTwo := by
  rw [sideOneTwo_eq h]
  exact hTan_pos (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (σ.θ_sum_of_hyp h)

theorem sideOneThree_lt_one : σ.sideTanOne < 1 := by
  rw [sideOneThree_eq h]
  exact hTan_lt_one (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem sideTwoThree_lt_one : σ.sideTanTwo < 1 := by
  rw [sideTwoThree_eq h]
  exact hTan_lt_one (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem sideOneTwo_lt_one : σ.sphTOneTwo < 1 := by
  rw [sideOneTwo_eq h]
  exact hTan_lt_one (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ)
    (σ.θ_sum_of_hyp h)

theorem oplus_three : σ.sphTOneTwo < oplus σ.sideTanOne σ.sideTanTwo := by
  rw [sideOneTwo_eq h, sideOneThree_eq h, sideTwoThree_eq h]
  exact hTan_lt_oplus (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ)
    (σ.θ_sum_of_hyp h)

theorem oplus_one : σ.sideTanTwo < oplus σ.sphTOneTwo σ.sideTanOne := by
  rw [sideOneTwo_eq h, sideOneThree_eq h, sideTwoThree_eq h,
    show hTan σ.θ₁ σ.θ₂ σ.θ₃ = hTan σ.θ₂ σ.θ₁ σ.θ₃ from (hTan_swap_left _ _ _).symm,
    show hTan σ.θ₁ σ.θ₃ σ.θ₂ = hTan σ.θ₃ σ.θ₁ σ.θ₂ from (hTan_swap_left _ _ _).symm]
  exact hTan_lt_oplus (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem oplus_two : σ.sideTanOne < oplus σ.sphTOneTwo σ.sideTanTwo := by
  rw [sideOneTwo_eq h, sideOneThree_eq h, sideTwoThree_eq h,
    show hTan σ.θ₂ σ.θ₃ σ.θ₁ = hTan σ.θ₃ σ.θ₂ σ.θ₁ from (hTan_swap_left _ _ _).symm]
  exact hTan_lt_oplus (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ)
    (by linarith [σ.θ_sum_of_hyp h])

theorem norm_vertexOne : ‖σ.vertexOne‖ = σ.sideTanOne := by
  rw [σ.vertexOne_eq_ray, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (sideOneThree_pos h)]

theorem norm_vertexTwo : ‖σ.vertexTwo‖ = σ.sideTanTwo := by
  rw [σ.vertexTwo_eq_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sideTwoThree_pos h)]

theorem norm_vertexOne_lt_one : ‖σ.vertexOne‖ < 1 := by
  rw [norm_vertexOne h]
  exact sideOneThree_lt_one h

theorem norm_vertexTwo_lt_one : ‖σ.vertexTwo‖ < 1 := by
  rw [norm_vertexTwo h]
  exact sideTwoThree_lt_one h

theorem placement_two :
    σ.vertexOne - σ.vertexTwo = -((σ.sphTOneTwo : ℂ) * exp (-((σ.θ₂ : ℂ) * I))) *
      (1 - σ.vertexTwo * σ.vertexOne) := by
  have hp := hTan_placement (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ)
    (by linarith [σ.θ_sum_of_hyp h])
  rw [hTan_swap_left σ.θ₁ σ.θ₂, ← sideOneThree_eq h, ← sideTwoThree_eq h, ← sideOneTwo_eq h] at hp
  rw [σ.vertexOne_eq_ray, σ.vertexTwo_eq_real]
  exact hp

theorem placement_one :
    σ.vertexTwo - σ.vertexOne = -((σ.sphTOneTwo : ℂ) * exp (((σ.θ₁ + σ.θ₃ : ℝ) : ℂ) * I)) *
      (1 - conj σ.vertexOne * σ.vertexTwo) := by
  have hp := hTan_placement (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₁_pos σ) (CompactShape.θ₁_le σ) (CompactShape.θ₂_pos σ) (CompactShape.θ₂_le σ) (CompactShape.θ₃_pos σ) (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.θ₃_le σ)
    (σ.θ_sum_of_hyp h)
  rw [← sideOneThree_eq h, ← sideTwoThree_eq h, ← sideOneTwo_eq h] at hp
  have hc := congrArg (fun w => exp ((σ.θ₃ : ℂ) * I) * conj w) hp
  simp only [map_sub, map_mul, map_neg, map_one, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, map_neg] at hc
  rw [σ.vertexOne_eq_ray, σ.vertexTwo_eq_real, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  have e1 : exp ((σ.θ₃ : ℂ) * I) * exp ((σ.θ₃ : ℂ) * -I) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    exact Complex.exp_zero
  have e2 : exp ((σ.θ₃ : ℂ) * I) * exp (-(-((σ.θ₁ : ℂ) * I))) =
      exp (((σ.θ₁ + σ.θ₃ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (σ.sideTanTwo : ℂ) - (σ.sideTanOne : ℂ) * exp ((σ.θ₃ : ℂ) * I)
      = exp ((σ.θ₃ : ℂ) * I) * ((σ.sideTanTwo : ℂ) * exp ((σ.θ₃ : ℂ) * -I) -
          (σ.sideTanOne : ℂ)) := by
        rw [mul_sub, mul_left_comm, e1, mul_one, mul_comm]
    _ = -((σ.sphTOneTwo : ℂ) * exp (((σ.θ₁ + σ.θ₃ : ℝ) : ℂ) * I)) *
          (1 - (σ.sideTanOne : ℂ) * exp ((σ.θ₃ : ℂ) * -I) * (σ.sideTanTwo : ℂ)) := by
        rw [hc, ← e2]
        ring_nf

theorem one_sub_vertexTwo_mul_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - σ.vertexTwo * z ≠ 0 := by
  have := one_sub_conj_mul_ne_zero (norm_vertexTwo_lt_one h) hz
  rwa [(show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _)] at this

theorem one_sub_conj_vertexOne_mul_ne_zero {z : ℂ} (hz : ‖z‖ < 1) :
    1 - conj σ.vertexOne * z ≠ 0 :=
  one_sub_conj_mul_ne_zero (norm_vertexOne_lt_one h) hz

theorem disc_vertexTwo_vertexOne :
    σ.disc σ.vertexTwo σ.vertexOne = -((σ.sphTOneTwo : ℂ) * exp (-((σ.θ₂ : ℂ) * I))) := by
  have hne := one_sub_vertexTwo_mul_ne_zero h (norm_vertexOne_lt_one h)
  rw [CompactShape.disc_eq_mob h, diskMoebius, (show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _), div_eq_iff hne, placement_two h]

theorem disc_vertexOne_vertexTwo :
    σ.disc σ.vertexOne σ.vertexTwo = -((σ.sphTOneTwo : ℂ) * exp (((σ.θ₁ + σ.θ₃ : ℝ) : ℂ) * I)) := by
  have hne := one_sub_conj_vertexOne_mul_ne_zero h (norm_vertexTwo_lt_one h)
  rw [CompactShape.disc_eq_mob h, diskMoebius, div_eq_iff hne, placement_one h]

theorem rotTwo_vertexOne : σ.rotTwo σ.vertexOne = (σ.sphTOneTwo : ℂ) := by
  rw [CompactShape.rotTwo, disc_vertexTwo_vertexOne h]
  simp only [mul_neg, neg_neg]
  rw [mul_left_comm, Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg, mul_one]

theorem rotOne_vertexTwo : σ.rotOne σ.vertexTwo = (σ.sphTOneTwo : ℂ) * exp ((σ.θ₁ : ℂ) * I) := by
  rw [CompactShape.rotOne, disc_vertexOne_vertexTwo h]
  simp only [mul_neg, neg_neg]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

omit h in
theorem rotOne_zero_eq : σ.rotOne 0 = (σ.sideTanOne : ℂ) := by
  rw [CompactShape.rotOne, CompactShape.disc, σ.vertexOne_eq_ray]
  simp only [zero_sub, mul_zero, sub_zero, div_one, mul_neg, neg_neg]
  rw [mul_left_comm, mul_comm (exp _), Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg, mul_one]

omit h in
theorem rotTwo_zero_eq : σ.rotTwo 0 = (σ.sideTanTwo : ℂ) * exp ((σ.θ₂ : ℂ) * I) := by
  rw [CompactShape.rotTwo, CompactShape.disc, σ.vertexTwo_eq_real]
  simp only [zero_sub, mul_zero, sub_zero, div_one, mul_neg, neg_neg]
  ring

theorem one_sub_mul_vertex_eq :
    1 - σ.vertexTwo * σ.vertexOne =
      -exp (((σ.θ₁ + σ.θ₂ + σ.θ₃ : ℝ) : ℂ) * I) * (1 - conj σ.vertexOne * σ.vertexTwo) := by
  have h2 := placement_two h
  have h1 := placement_one h
  have ht : (σ.sphTOneTwo : ℂ) ≠ 0 := by exact_mod_cast (sideOneTwo_pos h).ne'
  have hsum : (σ.sphTOneTwo : ℂ) * (exp (-((σ.θ₂ : ℂ) * I)) * (1 - σ.vertexTwo * σ.vertexOne) +
      exp (((σ.θ₁ + σ.θ₃ : ℝ) : ℂ) * I) * (1 - conj σ.vertexOne * σ.vertexTwo)) = 0 := by
    linear_combination h2 + h1
  have hs := (mul_eq_zero.1 hsum).resolve_left ht
  have e : exp (((σ.θ₁ + σ.θ₂ + σ.θ₃ : ℝ) : ℂ) * I) =
      exp ((σ.θ₂ : ℂ) * I) * exp (((σ.θ₁ + σ.θ₃ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e]
  linear_combination exp ((σ.θ₂ : ℂ) * I) * hs -
    (1 - σ.vertexTwo * σ.vertexOne) * Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg σ.θ₂

theorem rotTwo_eq_mul_mob (z : ℂ) : σ.rotTwo z = -exp ((σ.θ₂ : ℂ) * I) * diskMoebius σ.vertexTwo z := by
  rw [CompactShape.rotTwo, CompactShape.disc_eq_mob h, neg_mul]

theorem rotOne_eq_mul_mob (z : ℂ) :
    σ.rotOne z = -exp (-((σ.θ₃ : ℂ) * I)) * diskMoebius σ.vertexOne z := by
  rw [CompactShape.rotOne, CompactShape.disc_eq_mob h, neg_mul]

omit h in
theorem norm_neg_exp (x : ℝ) : ‖-exp ((x : ℂ) * I)‖ = 1 := by
  rw [norm_neg, _root_.Complex.norm_exp_ofReal_mul_I]

omit h in
theorem norm_neg_exp_neg (x : ℝ) : ‖-exp (-((x : ℂ) * I))‖ = 1 := by
  rw [norm_neg, show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    _root_.Complex.norm_exp_ofReal_mul_I]

theorem normSq_vertexTwo_ne_one : normSq σ.vertexTwo ≠ 1 := by
  have h1 := normSq_lt_one_of_norm_lt (norm_vertexTwo_lt_one h)
  exact h1.ne

theorem normSq_vertexOne_ne_one : normSq σ.vertexOne ≠ 1 := by
  have h1 := normSq_lt_one_of_norm_lt (norm_vertexOne_lt_one h)
  exact h1.ne

theorem rotOne_eq_mob_rotTwo {z : ℂ} (hz : ‖z‖ < 1) :
    σ.rotOne z = -exp ((σ.θ₁ : ℂ) * I) * diskMoebius σ.sphTOneTwo (σ.rotTwo z) := by
  have ht : -exp ((σ.θ₂ : ℂ) * I) * diskMoebius σ.vertexTwo σ.vertexOne = (σ.sphTOneTwo : ℂ) := by
    rw [← rotTwo_eq_mul_mob h, rotTwo_vertexOne h]
  have h1 := one_sub_conj_mul_ne_zero (norm_vertexTwo_lt_one h) (norm_vertexOne_lt_one h)
  have h2 := one_sub_conj_mul_ne_zero (norm_vertexTwo_lt_one h) hz
  have h3 := one_sub_conj_mul_ne_zero (norm_vertexOne_lt_one h) hz
  have hm : diskMoebius (diskMoebius σ.vertexTwo σ.vertexOne) (diskMoebius σ.vertexTwo z) =
      diskMoebius σ.vertexOne z *
        ((1 - σ.vertexTwo * conj σ.vertexOne) / (1 - conj σ.vertexTwo * σ.vertexOne)) := by
    exact Complex.diskMoebius_cocycle (normSq_vertexTwo_ne_one h) h1 h2 h3
  rw [rotTwo_eq_mul_mob h, ← ht, Complex.diskMoebius_mul_mul (norm_neg_exp σ.θ₂), hm, rotOne_eq_mul_mob h,
    (show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _)]
  have hk := one_sub_mul_vertex_eq h
  have h1' : 1 - σ.vertexTwo * σ.vertexOne ≠ 0 := by rwa [(show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _)] at h1
  have e : exp (((σ.θ₁ + σ.θ₂ + σ.θ₃ : ℝ) : ℂ) * I) =
      exp ((σ.θ₁ : ℂ) * I) * exp ((σ.θ₂ : ℂ) * I) * exp ((σ.θ₃ : ℂ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e] at hk
  have e3 := Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg σ.θ₃
  rw [show -exp ((σ.θ₁ : ℂ) * I) * (-exp ((σ.θ₂ : ℂ) * I) * (diskMoebius σ.vertexOne z *
      ((1 - σ.vertexTwo * conj σ.vertexOne) / (1 - σ.vertexTwo * σ.vertexOne)))) =
      exp ((σ.θ₁ : ℂ) * I) * exp ((σ.θ₂ : ℂ) * I) * (1 - σ.vertexTwo * conj σ.vertexOne) *
        diskMoebius σ.vertexOne z / (1 - σ.vertexTwo * σ.vertexOne) by ring, eq_div_iff h1']
  linear_combination (-(exp (-((σ.θ₃ : ℂ) * I)) * diskMoebius σ.vertexOne z)) * hk +
    (exp ((σ.θ₁ : ℂ) * I) * exp ((σ.θ₂ : ℂ) * I) * (1 - σ.vertexTwo * conj σ.vertexOne) *
      diskMoebius σ.vertexOne z) * e3

omit h in
theorem im_mob_ofReal (t : ℝ) (W : ℂ) :
    (diskMoebius (t : ℂ) W).im * normSq (1 - (t : ℂ) * W) = (1 - t ^ 2) * W.im := by
  have e := im_mob_mul_normSq (t : ℂ) W
  rw [Complex.conj_ofReal] at e
  rw [e]
  simp only [mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im, one_re,
    one_im, map_sub, map_one, map_mul, Complex.conj_ofReal]
  ring

omit h in
omit h in
theorem wallSide_one_eq_neg_im (z : ℂ) :
    σ.wallSide 1 z = -(exp (-((σ.θ₃ : ℂ) * I)) * z).im := by
  change (exp ((σ.θ₃ : ℂ) * I) * conj z).im = _
  rw [exp_neg_ofReal_mul_I_eq, exp_ofReal_mul_I]
  simp only [mul_im, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, I_re, I_im,
    conj_re, conj_im]
  ring

theorem wallSide_two_apply (z : ℂ) : σ.wallSide 2 z =
    σ.sideTanTwo * Real.sin σ.θ₂ * (1 + normSq z) -
      (1 + σ.sideTanTwo ^ 2) * Real.sin σ.θ₂ * z.re -
      (1 - σ.sideTanTwo ^ 2) * Real.cos σ.θ₂ * z.im := by
  change (-(exp ((σ.θ₂ : ℂ) * I) * ((z - σ.vertexTwo) *
    conj (1 - σ.eps * conj σ.vertexTwo * z)))).im = _
  rw [CompactShape.eps_of_hyp _ h, exp_ofReal_mul_I, σ.vertexTwo_eq_real]
  simp only [neg_im, mul_im, mul_re, add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im,
    I_re, I_im, conj_re, conj_im, one_re, one_im, map_sub, map_one, map_mul,
    Complex.conj_ofReal, normSq_apply]
  ring

theorem rotOne_im_mul_normSq {z : ℂ} (hz : ‖z‖ < 1) :
    (σ.rotOne z).im * normSq (1 - conj σ.vertexOne * z) =
      (1 - σ.sideTanOne ^ 2) * σ.wallSide 1 z := by
  have hD := one_sub_conj_vertexOne_mul_ne_zero h hz
  have e : σ.rotOne z * (normSq (1 - conj σ.vertexOne * z) : ℂ) =
      -(exp (-((σ.θ₃ : ℂ) * I)) * ((z - σ.vertexOne) * conj (1 - conj σ.vertexOne * z))) := by
    rw [rotOne_eq_mul_mob h, mul_assoc, mob_mul_normSq hD]
    ring
  have him := congrArg Complex.im e
  rw [Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add] at him
  rw [him, _root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.CompactShape.wallSide_one_eq, σ.vertexOne_eq_ray, exp_neg_ofReal_mul_I_eq, exp_ofReal_mul_I]
  simp only [neg_im, mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, add_re,
    add_im, conj_re, conj_im, map_sub, map_one, map_mul, Complex.conj_ofReal, one_re, one_im,
    map_add, Complex.conj_I, neg_re, neg_im]
  have hcs := Real.sin_sq_add_cos_sq σ.θ₃
  linear_combination (-(σ.sideTanOne ^ 2) * (Real.sin σ.θ₃ * z.re - Real.cos σ.θ₃ * z.im)) *
    hcs

theorem exp_neg_mul_rotTwo (z : ℂ) :
    exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z = -diskMoebius σ.vertexTwo z := by
  rw [rotTwo_eq_mul_mob h, neg_mul, mul_neg, ← mul_assoc, mul_comm (exp _), Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg,
    one_mul]

theorem exp_neg_mul_rotOne {z : ℂ} (hz : ‖z‖ < 1) :
    exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z = -diskMoebius σ.sphTOneTwo (σ.rotTwo z) := by
  rw [rotOne_eq_mob_rotTwo h hz, neg_mul, mul_neg, ← mul_assoc, mul_comm (exp _),
    Geometry.Euclidean.EuclidShape.exp_mul_I_mul_exp_neg, one_mul]

theorem rotTwo_rot_im_mul_normSq (z : ℂ) :
    (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im * normSq (1 - σ.vertexTwo * z) =
      -((1 - σ.sideTanTwo ^ 2) * σ.wallSide 0 z) := by
  have e := im_mob_mul_normSq σ.vertexTwo z
  rw [(show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _)] at e
  rw [exp_neg_mul_rotTwo h, neg_im, neg_mul, e, σ.vertexTwo_eq_real]
  change -((z - (σ.sideTanTwo : ℂ)) * conj (1 - (σ.sideTanTwo : ℂ) * z)).im =
    -((1 - σ.sideTanTwo ^ 2) * z.im)
  simp only [mul_im, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, conj_re, conj_im, one_re,
    one_im, map_sub, map_one, map_mul, Complex.conj_ofReal]
  ring

theorem wallSide_two_eq_rotTwo (z : ℂ) :
    σ.wallSide 2 z = (σ.rotTwo z).im * normSq (1 - σ.vertexTwo * z) := by
  rw [σ.wallSide_two_eq, CompactShape.eps_of_hyp _ h, (show conj σ.vertexTwo = σ.vertexTwo from Complex.conj_ofReal _), Complex.ofReal_one, one_mul]

theorem rotOne_rot_im_mul_normSq {z : ℂ} (hz : ‖z‖ < 1) :
    (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im *
        normSq (1 - (σ.sphTOneTwo : ℂ) * σ.rotTwo z) =
      -((1 - σ.sphTOneTwo ^ 2) * (σ.rotTwo z).im) := by
  rw [exp_neg_mul_rotOne h hz, neg_im, neg_mul, im_mob_ofReal]

omit h in
theorem normSq_pos_of_ne {w : ℂ} (hw : w ≠ 0) : 0 < normSq w := normSq_pos.2 hw

theorem norm_lt_one_of_mem {z : ℂ} (hz : z ∈ σ.triangle) : ‖z‖ < 1 := by
  have h1 := hz.1
  rw [CompactShape.plane_hyp h] at h1
  simpa using h1

theorem norm_rotTwo_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖σ.rotTwo z‖ < 1 := by
  rw [rotTwo_eq_mul_mob h, norm_mul, norm_neg_exp, one_mul]
  exact Complex.norm_diskMoebius_lt_one (norm_vertexTwo_lt_one h) hz

theorem norm_rotOne_lt_one {z : ℂ} (hz : ‖z‖ < 1) : ‖σ.rotOne z‖ < 1 := by
  rw [rotOne_eq_mul_mob h, norm_mul, norm_neg_exp_neg, one_mul]
  exact Complex.norm_diskMoebius_lt_one (norm_vertexOne_lt_one h) hz

theorem norm_rotTwo (z : ℂ) : ‖σ.rotTwo z‖ = ‖diskMoebius σ.vertexTwo z‖ := by
  rw [rotTwo_eq_mul_mob h, norm_mul, norm_neg_exp, one_mul]

theorem norm_rotOne (z : ℂ) : ‖σ.rotOne z‖ = ‖diskMoebius σ.vertexOne z‖ := by
  rw [rotOne_eq_mul_mob h, norm_mul, norm_neg_exp_neg, one_mul]

omit h in
theorem re_nonneg_of_sector {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ Real.pi / 2) {W : ℂ}
    (h1 : 0 ≤ W.im) (h2 : (exp (-((θ : ℂ) * I)) * W).im ≤ 0) : 0 ≤ W.re := by
  rw [exp_neg_ofReal_mul_I_eq] at h2
  simp only [mul_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, I_re, I_im] at h2
  have hs := Geometry.Euclidean.EuclidShape.sin_pos_aux hθ hθ'
  have hc := Geometry.Euclidean.EuclidShape.cos_nonneg_aux hθ hθ'
  nlinarith

omit h in
theorem sector_three {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ z.im ∧ (exp (-((σ.θ₃ : ℂ) * I)) * z).im ≤ 0 := by
  refine ⟨hz.2 0, ?_⟩
  have := hz.2 1
  rw [DifferentialGeometry.Topology.ThreeManifold.Seifert.HypFold.wallSide_one_eq_neg_im] at this
  linarith

theorem sector_two {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ (σ.rotTwo z).im ∧ (exp (-((σ.θ₂ : ℂ) * I)) * σ.rotTwo z).im ≤ 0 := by
  have hz1 := norm_lt_one_of_mem h hz
  have hp := normSq_pos_of_ne (one_sub_vertexTwo_mul_ne_zero h hz1)
  have ht1 := sideTwoThree_lt_one h
  have ht0 := sideTwoThree_pos h
  constructor
  · have h2 := hz.2 2
    rw [wallSide_two_eq_rotTwo h] at h2
    exact nonneg_of_mul_nonneg_left h2 hp
  · have h0 := hz.2 0
    have e := rotTwo_rot_im_mul_normSq h z
    have : 0 ≤ (1 - σ.sideTanTwo ^ 2) * σ.wallSide 0 z := by
      apply mul_nonneg _ h0
      nlinarith
    by_contra hc
    push Not at hc
    have := mul_pos hc hp
    linarith

theorem sector_one {z : ℂ} (hz : z ∈ σ.triangle) :
    0 ≤ (σ.rotOne z).im ∧ (exp (-((σ.θ₁ : ℂ) * I)) * σ.rotOne z).im ≤ 0 := by
  have hz1 := norm_lt_one_of_mem h hz
  constructor
  · have hp := normSq_pos_of_ne (one_sub_conj_vertexOne_mul_ne_zero h hz1)
    have e := rotOne_im_mul_normSq h hz1
    have h1 := hz.2 1
    have ht1 := sideOneThree_lt_one h
    have ht0 := sideOneThree_pos h
    have : 0 ≤ (1 - σ.sideTanOne ^ 2) * σ.wallSide 1 z := by
      apply mul_nonneg _ h1
      nlinarith
    rw [← e] at this
    exact nonneg_of_mul_nonneg_left this hp
  · have hW := (sector_two h hz).1
    have e := rotOne_rot_im_mul_normSq h hz1
    have ht1 := sideOneTwo_lt_one h
    have ht0 := sideOneTwo_pos h
    have hne : 1 - (σ.sphTOneTwo : ℂ) * σ.rotTwo z ≠ 0 := by
      have := one_sub_conj_mul_ne_zero (a := (σ.sphTOneTwo : ℂ))
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1)
        (norm_rotTwo_lt_one h hz1)
      rwa [Complex.conj_ofReal] at this
    have hp := normSq_pos_of_ne hne
    have : 0 ≤ (1 - σ.sphTOneTwo ^ 2) * (σ.rotTwo z).im := by
      apply mul_nonneg _ hW
      nlinarith
    by_contra hc
    push Not at hc
    have := mul_pos hc hp
    linarith

end Hyp

end HypFold

end DifferentialGeometry.Topology.ThreeManifold.Seifert
