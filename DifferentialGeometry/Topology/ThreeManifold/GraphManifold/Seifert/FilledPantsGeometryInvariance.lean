module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryMoves
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FilledPantsGeometryOverlap
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

public section

set_option autoImplicit false

noncomputable section
open Set Complex Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert





open ConeShape

variable {σ : ConeShape} (D : σ.FoldData) (n : FilledPantsGeometryOverlap.Numbers)

theorem eC_add_int (t : ℝ) (k : ℤ) : eC (t + k) = eC t := by
  rw [eC_add, eC_int, mul_one]

theorem liftT_congr {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) : FilledPantsGeometryOverlap.liftT D n p' = FilledPantsGeometryOverlap.liftT D n p := by
  unfold FilledPantsGeometryOverlap.liftT
  rw [hz, h2, eC_add_int]

theorem tubeOne_congr {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) : FilledPantsGeometryOverlap.tubeOne D n p' = FilledPantsGeometryOverlap.tubeOne D n p := by
  unfold FilledPantsGeometryOverlap.tubeOne
  rw [hz, h2]
  apply Prod.ext
  · change Hyperbolic.coneDisc σ.vertexOne (zOf p) * (eC _ : ℂ) = Hyperbolic.coneDisc σ.vertexOne (zOf p) * (eC _ : ℂ)
    congr 2
    rw [show (n.a₁ : ℝ) * (p 2 + k + FilledPantsGeometryOverlap.betaOne D n (zOf p)) =
      n.a₁ * (p 2 + FilledPantsGeometryOverlap.betaOne D n (zOf p)) + ((n.a₁ * k : ℤ) : ℝ) by push_cast; ring, eC_add_int]
  · change eC _ = eC _
    rw [show (n.p₁ : ℝ) * (p 2 + k + FilledPantsGeometryOverlap.betaOne D n (zOf p)) =
      n.p₁ * (p 2 + FilledPantsGeometryOverlap.betaOne D n (zOf p)) + ((n.p₁ * k : ℤ) : ℝ) by push_cast; ring, eC_add_int]

theorem tubeTwo_congr {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) : FilledPantsGeometryOverlap.tubeTwo D n p' = FilledPantsGeometryOverlap.tubeTwo D n p := by
  unfold FilledPantsGeometryOverlap.tubeTwo
  rw [hz, h2]
  apply Prod.ext
  · change exp (σ.θ₂ * I) * Hyperbolic.coneDisc σ.vertexTwo (zOf p) * (eC _ : ℂ) =
      exp (σ.θ₂ * I) * Hyperbolic.coneDisc σ.vertexTwo (zOf p) * (eC _ : ℂ)
    congr 2
    rw [show (n.a₂ : ℝ) * (p 2 + k + FilledPantsGeometryOverlap.betaTwo D n (zOf p)) =
      n.a₂ * (p 2 + FilledPantsGeometryOverlap.betaTwo D n (zOf p)) + ((n.a₂ * k : ℤ) : ℝ) by push_cast; ring, eC_add_int]
  · change eC _ = eC _
    rw [show (n.p₂ : ℝ) * (p 2 + k + FilledPantsGeometryOverlap.betaTwo D n (zOf p)) =
      n.p₂ * (p 2 + FilledPantsGeometryOverlap.betaTwo D n (zOf p)) + ((n.p₂ * k : ℤ) : ℝ) by push_cast; ring, eC_add_int]

theorem flip_congr {c : ℝ} {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) :
    zOf (flipMap c p') = zOf (flipMap c p) ∧ flipMap c p' 2 = flipMap c p 2 + ((-k : ℤ) : ℝ) := by
  refine ⟨by rw [coe_logPoint_flipMap, coe_logPoint_flipMap, hz], ?_⟩
  rw [flipMap_two, flipMap_two, h2]
  push_cast
  ring

theorem liftS_congr {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) : FilledPantsGeometryOverlap.liftS D n p' = FilledPantsGeometryOverlap.liftS D n p := by
  obtain ⟨h1, h2'⟩ := flip_congr (c := n.c₀) hz k h2
  unfold FilledPantsGeometryOverlap.liftS
  rw [liftT_congr D n h1 (-k) h2']

theorem tubeOneS_congr {p p' : ModelCoordinates} (hz : zOf p' = zOf p) (k : ℤ)
    (h2 : p' 2 = p 2 + k) : FilledPantsGeometryOverlap.tubeOneS D n p' = FilledPantsGeometryOverlap.tubeOneS D n p := by
  obtain ⟨h1, h2'⟩ := flip_congr (c := n.c₀) hz k h2
  unfold FilledPantsGeometryOverlap.tubeOneS
  rw [tubeOne_congr D n h1 (-k) h2']

theorem liftT_rhoOne {p : ModelCoordinates} (hV : zOf p ∈ D.V 1) (hre : 3 / 2 < (D.f (zOf p)).re) :
    FilledPantsGeometryOverlap.liftT D n (FilledPantsGeometryMoves.rhoOne σ p) = conjPair (FilledPantsGeometryOverlap.liftT D n p) := by
  unfold FilledPantsGeometryOverlap.liftT conjPair
  rw [FilledPantsGeometryMoves.zOf_rhoOne, FilledPantsGeometryMoves.rhoOne_two, D.f_refl 1 _ hV, basePhase_conj_of_gt _ _ hre, eC_neg, mul_inv]

theorem liftT_rhoTwo {p : ModelCoordinates} (hV : zOf p ∈ D.V 2)
    (hre1 : -(3 / 2) < (D.f (zOf p)).re) (hre2 : (D.f (zOf p)).re < 3 / 2) :
    FilledPantsGeometryOverlap.liftT D n (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p) = conjPair (FilledPantsGeometryOverlap.liftT D n p) := by
  have hp : 0 < (zOf p).im := D.im_pos_of_mem_V hV
  unfold FilledPantsGeometryOverlap.liftT conjPair
  rw [FilledPantsGeometryMoves.zOf_rhoTwo σ _ p hp, FilledPantsGeometryMoves.rhoTwo_two, D.f_refl 2 _ hV, basePhase_conj_of_mid _ _ hre1 hre2]
  congr 1
  rw [mul_inv, eC, eC, ← mul_assoc, ← Circle.exp_add, ← Circle.exp_neg]
  congr 2
  ring

theorem betaOne_refl_one {z : ℂ} (hV : z ∈ D.V 1) (hre : -(3 / 2) < (D.f z).re) :
    FilledPantsGeometryOverlap.betaOne D n (σ.refl 1 z) = -FilledPantsGeometryOverlap.betaOne D n z := by
  unfold FilledPantsGeometryOverlap.betaOne
  rw [D.f_refl 1 z hV, phaseArg_conj_of_lt hre]
  ring

theorem tubeOne_rhoOne {p : ModelCoordinates} (hV : zOf p ∈ D.V 1)
    (hre : -(3 / 2) < (D.f (zOf p)).re) :
    FilledPantsGeometryOverlap.tubeOne D n (FilledPantsGeometryMoves.rhoOne σ p) = conjPair (FilledPantsGeometryOverlap.tubeOne D n p) := by
  unfold FilledPantsGeometryOverlap.tubeOne conjPair
  rw [FilledPantsGeometryMoves.zOf_rhoOne, FilledPantsGeometryMoves.rhoOne_two, betaOne_refl_one D n hV hre, σ.coneDisc_vertexOne_refl_one]
  apply Prod.ext
  · change conj (Hyperbolic.coneDisc σ.vertexOne (zOf p)) * (eC _ : ℂ) =
      conj (Hyperbolic.coneDisc σ.vertexOne (zOf p) * (eC _ : ℂ))
    rw [map_mul, ← Circle.coe_inv_eq_conj, ← eC_neg]
    congr 3
    ring
  · change eC _ = (eC _)⁻¹
    rw [← eC_neg]
    congr 1
    ring

variable {n}

theorem coneDisc_rot_one {z : ℂ} (hz : 0 < z.im) :
    Hyperbolic.coneDisc σ.vertexOne (σ.refl 1 (σ.refl 2 z)) =
      exp (((-2 * σ.θ₁ : ℝ) : ℂ) * I) * Hyperbolic.coneDisc σ.vertexOne z := by
  have hc : z ≠ σ.centre := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [σ.coneDisc_vertexOne_refl_one, σ.coneDisc_vertexOne_refl_two hc, map_mul,
    Complex.conj_conj, ← exp_conj]
  congr 2
  simp only [map_mul, conj_I, conj_ofReal, map_ofNat]
  push_cast
  ring

theorem tubeOne_screw (hθ₁ : σ.θ₁ * n.p₁ = Real.pi) (hb₁ : (n.p₁ : ℤ) * n.b₁ - n.a₁ * n.q₁ = 1)
    {p : ModelCoordinates} (hd : zOf p ∈ FilledPantsGeometryDomain.discOne D hθ₁)
    (hd' : zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p)) ∈ FilledPantsGeometryDomain.discOne D hθ₁) :
    FilledPantsGeometryOverlap.tubeOne D n (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p)) = FilledPantsGeometryOverlap.tubeOne D n p := by
  have hz : zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p)) = σ.refl 1 (σ.refl 2 (zOf p)) := by
    rw [FilledPantsGeometryMoves.zOf_rhoOne, FilledPantsGeometryMoves.zOf_rhoTwo σ _ p hd.1]
  have h2 : FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p) 2 = p 2 - n.k₁ := by
    rw [FilledPantsGeometryMoves.rhoOne_two, FilledPantsGeometryMoves.rhoTwo_two]; ring
  have hrot := coneDisc_rot_one hd.1 (σ := σ)
  have hp0 : (n.p₁ : ℝ) ≠ 0 := by exact_mod_cast FilledPantsGeometryWalls.p₁_ne_zero hθ₁
  have hθ : σ.θ₁ = Real.pi / n.p₁ := by rw [← hθ₁, mul_div_cancel_right₀ _ hp0]
  have hf : D.f (zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p))) = D.f (zOf p) := by
    rw [(FilledPantsGeometryDomain.radiusOne_spec D hθ₁ hd'.1 hd'.2).2.1, (FilledPantsGeometryDomain.radiusOne_spec D hθ₁ hd.1 hd.2).2.1, hz,
      coneApexOne, coneApexOne, hrot, mul_pow, ← exp_nat_mul]
    have hp0' : (n.p₁ : ℂ) ≠ 0 := by exact_mod_cast hp0
    have : (n.p₁ : ℂ) * (((-2 * σ.θ₁ : ℝ) : ℂ) * I) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hθ]; push_cast; field_simp
    rw [this, exp_int_mul_two_pi_mul_I, one_mul]
  have hβ : FilledPantsGeometryOverlap.betaOne D n (zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p))) = FilledPantsGeometryOverlap.betaOne D n (zOf p) := by
    unfold FilledPantsGeometryOverlap.betaOne; rw [hf]
  have hk := FilledPantsGeometryOverlap.kOne_mul hθ₁
  unfold FilledPantsGeometryOverlap.tubeOne
  rw [hβ, h2]
  apply Prod.ext
  · change Hyperbolic.coneDisc σ.vertexOne (zOf (FilledPantsGeometryMoves.rhoOne σ (FilledPantsGeometryMoves.rhoTwo σ n.k₁ p))) * (eC _ : ℂ) =
      Hyperbolic.coneDisc σ.vertexOne (zOf p) * (eC _ : ℂ)
    rw [hz, hrot,
      show exp (((-2 * σ.θ₁ : ℝ) : ℂ) * I) = (Circle.exp (-2 * σ.θ₁) : ℂ)
        from (Circle.coe_exp (-2 * σ.θ₁)).symm,
      mul_comm, ← mul_assoc, ← Circle.coe_mul, eC, eC, ← Circle.exp_add, mul_comm]
    congr 2
    have hb' : (n.p₁ : ℝ) * n.b₁ - n.a₁ * n.q₁ = 1 := by exact_mod_cast hb₁
    have : 2 * Real.pi * (n.a₁ * (p 2 - n.k₁ + FilledPantsGeometryOverlap.betaOne D n (zOf p))) + -2 * σ.θ₁ =
        2 * Real.pi * (n.a₁ * (p 2 + FilledPantsGeometryOverlap.betaOne D n (zOf p))) + ((-n.b₁ : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hθ, FilledPantsGeometryOverlap.Numbers.k₁]
      push_cast
      field_simp
      linear_combination hb'
    rw [this, Circle.exp_add _ ((-n.b₁ : ℤ) * (2 * Real.pi) : ℝ), Circle.exp_int_mul_two_pi,
      mul_one]
  · change eC _ = eC _
    rw [show (n.p₁ : ℝ) * (p 2 - n.k₁ + FilledPantsGeometryOverlap.betaOne D n (zOf p)) =
      n.p₁ * (p 2 + FilledPantsGeometryOverlap.betaOne D n (zOf p)) + ((-n.q₁ : ℤ) : ℝ) by push_cast; linear_combination -hk,
      eC_add_int]

theorem coneDisc_rot_two {z : ℂ} (hz : 0 < z.im) :
    Hyperbolic.coneDisc σ.vertexTwo (σ.refl 2 (σ.refl 0 z)) =
      exp (((-2 * σ.θ₂ : ℝ) : ℂ) * I) * Hyperbolic.coneDisc σ.vertexTwo z := by
  have hz0 : 0 < (σ.refl 0 z).im := σ.refl_im_pos hz 0
  have hc : σ.refl 0 z ≠ σ.centre := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [σ.coneDisc_vertexTwo_refl_two hc, σ.coneDisc_vertexTwo_refl_zero, Complex.conj_conj]
  congr 1
  rw [show 2 * (((Real.pi - σ.θ₂ : ℝ)) : ℂ) * I = ((-2 * σ.θ₂ : ℝ) : ℂ) * I + 2 * Real.pi * I by
    push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]

theorem tubeTwo_screw (hθ₂ : σ.θ₂ * n.p₂ = Real.pi) (hb₂ : (n.p₂ : ℤ) * n.b₂ - n.a₂ * n.q₂ = 1)
    {p : ModelCoordinates} (hd : zOf p ∈ FilledPantsGeometryDomain.discTwo D hθ₂)
    (hd' : zOf (FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p)) ∈ FilledPantsGeometryDomain.discTwo D hθ₂) :
    FilledPantsGeometryOverlap.tubeTwo D n (FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p)) = FilledPantsGeometryOverlap.tubeTwo D n p := by
  have hz : zOf (FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p)) = σ.refl 2 (σ.refl 0 (zOf p)) := by
    rw [FilledPantsGeometryMoves.zOf_rhoTwo σ _ _ (by rw [FilledPantsGeometryMoves.zOf_rhoZero]; exact σ.refl_im_pos hd.1 0), FilledPantsGeometryMoves.zOf_rhoZero]
  have h2 : FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p) 2 = p 2 - n.k₂ := by
    rw [FilledPantsGeometryMoves.rhoTwo_two, FilledPantsGeometryMoves.rhoZero_two, FilledPantsGeometryOverlap.Numbers.c₀]; ring
  have hrot := coneDisc_rot_two hd.1 (σ := σ)
  have hp0 : (n.p₂ : ℝ) ≠ 0 := by exact_mod_cast FilledPantsGeometryWalls.p₂_ne_zero hθ₂
  have hθ : σ.θ₂ = Real.pi / n.p₂ := by rw [← hθ₂, mul_div_cancel_right₀ _ hp0]
  have hf : D.f (zOf (FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p))) = D.f (zOf p) := by
    rw [(FilledPantsGeometryDomain.radiusTwo_spec D hθ₂ hd'.1 hd'.2).2.1, (FilledPantsGeometryDomain.radiusTwo_spec D hθ₂ hd.1 hd.2).2.1, hz,
      coneApexTwo, coneApexTwo, hrot, mul_pow, ← exp_nat_mul]
    have hp0' : (n.p₂ : ℂ) ≠ 0 := by exact_mod_cast hp0
    have : (n.p₂ : ℂ) * (((-2 * σ.θ₂ : ℝ) : ℂ) * I) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hθ]; push_cast; field_simp
    rw [this, exp_int_mul_two_pi_mul_I, one_mul]
  have hβ : FilledPantsGeometryOverlap.betaTwo D n (zOf (FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p))) = FilledPantsGeometryOverlap.betaTwo D n (zOf p) := by
    unfold FilledPantsGeometryOverlap.betaTwo; rw [hf]
  have hk := FilledPantsGeometryOverlap.kTwo_mul hθ₂
  unfold FilledPantsGeometryOverlap.tubeTwo
  rw [hβ, h2]
  apply Prod.ext
  · change exp (σ.θ₂ * I) * Hyperbolic.coneDisc σ.vertexTwo (zOf (FilledPantsGeometryMoves.rhoTwo σ n.k₁ (FilledPantsGeometryMoves.rhoZero n.c₀ p))) *
      (eC _ : ℂ) = exp (σ.θ₂ * I) * Hyperbolic.coneDisc σ.vertexTwo (zOf p) * (eC _ : ℂ)
    have key : Circle.exp (-2 * σ.θ₂) * eC (n.a₂ * (p 2 - n.k₂ + FilledPantsGeometryOverlap.betaTwo D n (zOf p))) =
        eC (n.a₂ * (p 2 + FilledPantsGeometryOverlap.betaTwo D n (zOf p))) := by
      rw [eC, eC, ← Circle.exp_add]
      have hb' : (n.p₂ : ℝ) * n.b₂ - n.a₂ * n.q₂ = 1 := by exact_mod_cast hb₂
      have : -2 * σ.θ₂ + 2 * Real.pi * (n.a₂ * (p 2 - n.k₂ + FilledPantsGeometryOverlap.betaTwo D n (zOf p))) =
          2 * Real.pi * (n.a₂ * (p 2 + FilledPantsGeometryOverlap.betaTwo D n (zOf p))) +
            ((-n.b₂ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hθ, FilledPantsGeometryOverlap.Numbers.k₂]
        push_cast
        field_simp
        linear_combination hb'
      rw [this, Circle.exp_add _ ((-n.b₂ : ℤ) * (2 * Real.pi) : ℝ), Circle.exp_int_mul_two_pi,
        mul_one]
    rw [hz, hrot,
      show exp (((-2 * σ.θ₂ : ℝ) : ℂ) * I) = (Circle.exp (-2 * σ.θ₂) : ℂ)
        from (Circle.coe_exp (-2 * σ.θ₂)).symm,
      ← key, Circle.coe_mul]
    ring
  · change eC _ = eC _
    rw [show (n.p₂ : ℝ) * (p 2 - n.k₂ + FilledPantsGeometryOverlap.betaTwo D n (zOf p)) =
      n.p₂ * (p 2 + FilledPantsGeometryOverlap.betaTwo D n (zOf p)) + ((-n.q₂ : ℤ) : ℝ) by push_cast; linear_combination -hk,
      eC_add_int]





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
