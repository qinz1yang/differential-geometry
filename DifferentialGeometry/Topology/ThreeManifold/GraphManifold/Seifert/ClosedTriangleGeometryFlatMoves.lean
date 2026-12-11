module

public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatFold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryRelation
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace ClosedTriangleGeometryFlatMoves


theorem eC_int_mul_add (a n : ℤ) (s : ℝ) : eC (a * (s + n)) = eC (a * s) := by
  rw [show (a : ℝ) * (s + n) = a * s + ((a * n : ℤ) : ℝ) by rw [Int.cast_mul]; ring, eC_add,
    eC_int, mul_one]

theorem eC_nat_mul_sub (p : ℕ) (hp : 0 < p) (q : ℤ) (s : ℝ) :
    eC (p * (s - q / p)) = eC (p * s) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [show (p : ℝ) * (s - q / p) = p * s + ((-q : ℤ) : ℝ) by
      rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ hp0]
      push_cast
      ring, eC_add,
    eC_int, mul_one]

theorem tube_rot {p : ℕ} (hp : 0 < p) {q a b : ℤ} (hb : (p : ℤ) * b - a * q = 1) (w : ℂ)
    (s : ℝ) : ((Circle.exp (-2 * Real.pi / p) : ℂ) * w * (eC (a * (s - q / p)) : ℂ),
      eC (p * (s - q / p))) = (w * (eC (a * s) : ℂ), eC (p * s)) := by
  rw [eC_nat_mul_sub p hp]
  congr 1
  have key : Circle.exp (-2 * Real.pi / p) * eC (a * (s - q / p)) = eC (a * s) := by
    rw [eC, eC, ← Circle.exp_add]
    have hb' : ((p : ℝ) * b - a * q) = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) hb
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have : -2 * Real.pi / p + 2 * Real.pi * (a * (s - q / p)) =
        2 * Real.pi * (a * s) + ((-b : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp
      linear_combination hb'
    rw [this, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  have := congrArg (fun c : Circle => (c : ℂ) * w) key
  simp only [Circle.coe_mul] at this
  linear_combination this

namespace FlatDatum

variable (K : ClosedTriangleGeometryFlatLifts.FlatDatum)

section Deck

protected def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.deck (n : ℤ) : ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates := fibreTranslation (n * K.ℓ)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.metric_deck (n : ℤ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric K.m.coneProfile.metric (K.deck n) = K.m.coneProfile.metric :=
  fibreTranslation_isometry _ _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.planeOf_deck (n : ℤ) (x : ModelCoordinates) : SolidTorus.planeOf (K.deck n x) = SolidTorus.planeOf x :=
  planeOf_fibreTranslation _ _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.two_deck (n : ℤ) (x : ModelCoordinates) : K.deck n x 2 = x 2 + n * K.ℓ :=
  fibreTranslation_two _ _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.div_deck (n : ℤ) (x : ModelCoordinates) : K.deck n x 2 / K.ℓ = x 2 / K.ℓ + n := by
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.two_deck, add_div, mul_div_cancel_right₀ _ K.ℓ_ne]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.liftP_shift {y y' : ModelCoordinates} (n : ℤ) (hp : SolidTorus.planeOf y' = SolidTorus.planeOf y)
    (h2 : y' 2 / K.ℓ = y 2 / K.ℓ + n) : K.liftP y' = K.liftP y := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftP
  rw [hp, h2, eC_add, eC_int, mul_one]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.liftP_deck (n : ℤ) (x : ModelCoordinates) : K.liftP (K.deck n x) = K.liftP x :=
  K.liftP_shift n (K.planeOf_deck n x) (K.div_deck n x)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.liftM_deck (n : ℤ) (x : ModelCoordinates) : K.liftM (K.deck n x) = K.liftM x := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM
  congr 1
  apply K.liftP_shift (-n)
  · rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ClosedTriangleGeometryFlatLifts.FlatDatum.planeOf_deck]
  · rw [ClosedTriangleGeometryFlatLifts.reflectMap_two, ClosedTriangleGeometryFlatLifts.reflectMap_two, sub_div, sub_div, K.div_deck]
    push_cast
    ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.tubeOne_shift {y y' : ModelCoordinates} (n : ℤ) (hp : SolidTorus.planeOf y' = SolidTorus.planeOf y)
    (h2 : y' 2 / K.ℓ = y 2 / K.ℓ + n) : K.tubeOne y' = K.tubeOne y := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeOne ClosedTriangleGeometryFlatLifts.FlatDatum.sOne
  rw [hp, h2, show y 2 / K.ℓ + n + K.betaOne (SolidTorus.planeOf y) =
    y 2 / K.ℓ + K.betaOne (SolidTorus.planeOf y) + n by ring, eC_int_mul_add,
    show ((K.σ.p₁ : ℕ) : ℝ) = ((K.σ.p₁ : ℤ) : ℝ) by push_cast; rfl, eC_int_mul_add]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.tubeTwo_shift {y y' : ModelCoordinates} (n : ℤ) (hp : SolidTorus.planeOf y' = SolidTorus.planeOf y)
    (h2 : y' 2 / K.ℓ = y 2 / K.ℓ + n) : K.tubeTwo y' = K.tubeTwo y := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeTwo ClosedTriangleGeometryFlatLifts.FlatDatum.sTwo
  rw [hp, h2, show y 2 / K.ℓ + n + K.betaTwo (SolidTorus.planeOf y) =
    y 2 / K.ℓ + K.betaTwo (SolidTorus.planeOf y) + n by ring, eC_int_mul_add,
    show ((K.σ.p₂ : ℕ) : ℝ) = ((K.σ.p₂ : ℤ) : ℝ) by push_cast; rfl, eC_int_mul_add]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.tubeThree_shift {y y' : ModelCoordinates} (n : ℤ) (hp : SolidTorus.planeOf y' = SolidTorus.planeOf y)
    (h2 : y' 2 / K.ℓ = y 2 / K.ℓ + n) : K.tubeThree y' = K.tubeThree y := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeThree ClosedTriangleGeometryFlatLifts.FlatDatum.sThree
  rw [hp, h2, show y 2 / K.ℓ + n + K.betaThree = y 2 / K.ℓ + K.betaThree + n by ring,
    eC_int_mul_add, show ((K.σ.p₃ : ℕ) : ℝ) = ((K.σ.p₃ : ℤ) : ℝ) by push_cast; rfl,
    eC_int_mul_add]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv_deck (n : ℤ) (x : ModelCoordinates) :
    K.tubeOne (K.rotThreeInv (K.deck n x)) = K.tubeOne (K.rotThreeInv x) := by
  refine K.tubeOne_shift n ?_ ?_
  · rw [ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, SolidTorus.planeOf_ofPlane, SolidTorus.planeOf_ofPlane, ClosedTriangleGeometryFlatLifts.FlatDatum.planeOf_deck]
  · rw [ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, ClosedTriangleGeometryFlatLifts.FlatDatum.rotThreeInv, SolidTorus.ofPlane_apply_two, SolidTorus.ofPlane_apply_two, add_div, add_div,
      K.div_deck]
    ring

end Deck

section Screws

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.coe_pOne : ((K.pOne : ℕ) : ℝ) = K.σ.p₁ := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.coe_pTwo : ((K.pTwo : ℕ) : ℝ) = K.σ.p₂ := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.planeOf_screwOne (x : ModelCoordinates) : SolidTorus.planeOf (K.screwOne x) =
    K.σ.vertexOne + (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) * (SolidTorus.planeOf x - K.σ.vertexOne) :=
  K.planeOf_screw _ _ _ x

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.planeOf_screwTwo (x : ModelCoordinates) : SolidTorus.planeOf (K.screwTwo x) =
    K.σ.vertexTwo + (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) * (SolidTorus.planeOf x - K.σ.vertexTwo) :=
  K.planeOf_screw _ _ _ x

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.planeOf_screwThree (x : ModelCoordinates) :
    SolidTorus.planeOf (K.screwThree x) = (Circle.exp (-2 * Real.pi / K.σ.p₃) : ℂ) * SolidTorus.planeOf x := by
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree, K.planeOf_screw, sub_zero, zero_add]
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.two_screwThree (x : ModelCoordinates) :
    K.screwThree x 2 = x 2 - K.ℓ * K.q₃ / K.σ.p₃ := by
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree, K.two_screw]
  simp only [planeCrossC, zero_re, zero_im, zero_mul, sub_zero, mul_zero, zero_div]
  rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.rotOne_screwOne (x : ModelCoordinates) : K.σ.rotOne (SolidTorus.planeOf (K.screwOne x)) =
    (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) * K.σ.rotOne (SolidTorus.planeOf x) := by
  rw [K.planeOf_screwOne, Euclidean.EuclidShape.rotOne, Euclidean.EuclidShape.rotOne]
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwo_screwTwo (x : ModelCoordinates) : K.σ.rotTwo (SolidTorus.planeOf (K.screwTwo x)) =
    (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) * K.σ.rotTwo (SolidTorus.planeOf x) := by
  rw [K.planeOf_screwTwo, Euclidean.EuclidShape.rotTwo, Euclidean.EuclidShape.rotTwo]
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.apexOne_screwOne (x : ModelCoordinates) :
    K.σ.apexOne (SolidTorus.planeOf (K.screwOne x)) = K.σ.apexOne (SolidTorus.planeOf x) := by
  rw [Euclidean.EuclidShape.apexOne, Euclidean.EuclidShape.apexOne, K.rotOne_screwOne, mul_pow,
    Complex.circle_exp_pow_eq_one K.p₁_pos, one_mul]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.apexTwo_screwTwo (x : ModelCoordinates) :
    K.σ.apexTwo (SolidTorus.planeOf (K.screwTwo x)) = K.σ.apexTwo (SolidTorus.planeOf x) := by
  rw [Euclidean.EuclidShape.apexTwo, Euclidean.EuclidShape.apexTwo, K.rotTwo_screwTwo, mul_pow,
    Complex.circle_exp_pow_eq_one K.p₂_pos, one_mul]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.sOne_screwOne (x : ModelCoordinates) :
    K.sOne (K.screwOne x) = K.sOne x - K.q₁ / K.σ.p₁ := by
  have h2 := K.two_screw K.σ.vertexOne K.pOne K.q₁ x
  rw [K.coe_pOne] at h2
  change K.screwOne x 2 = _ at h2
  have hp := K.planeOf_screwOne x
  have hpsi : K.phase.psi K.σ.vertexOne (K.σ.vertexOne +
      (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) * (SolidTorus.planeOf x - K.σ.vertexOne)) -
      K.phase.psi K.σ.vertexOne (SolidTorus.planeOf x) =
      -(K.c * planeCrossC K.σ.vertexOne ((Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) *
        (SolidTorus.planeOf x - K.σ.vertexOne) - (SolidTorus.planeOf x - K.σ.vertexOne)) / 2) := by
    simp only [PhaseData.psi, ClosedTriangleGeometryFlatLifts.FlatDatum.phase_c, planeCrossC, add_re, add_im, sub_re, sub_im]
    ring
  have hsub : K.phase.psi K.σ.vertexOne (K.σ.vertexOne +
      (Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) * (SolidTorus.planeOf x - K.σ.vertexOne)) =
      K.phase.psi K.σ.vertexOne (SolidTorus.planeOf x) +
        -(K.c * planeCrossC K.σ.vertexOne ((Circle.exp (-2 * Real.pi / K.σ.p₁) : ℂ) *
          (SolidTorus.planeOf x - K.σ.vertexOne) - (SolidTorus.planeOf x - K.σ.vertexOne)) / 2) := by
    rw [← hpsi]
    ring
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.sOne ClosedTriangleGeometryFlatLifts.FlatDatum.betaOne
  rw [K.apexOne_screwOne, h2, hp, hsub]
  have hℓ := K.ℓ_ne
  have hp₁ : (K.σ.p₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.p₁_pos.ne'
  field_simp
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.sTwo_screwTwo (x : ModelCoordinates) :
    K.sTwo (K.screwTwo x) = K.sTwo x - K.q₂ / K.σ.p₂ := by
  have h2 := K.two_screw K.σ.vertexTwo K.pTwo K.q₂ x
  rw [K.coe_pTwo] at h2
  change K.screwTwo x 2 = _ at h2
  have hp := K.planeOf_screwTwo x
  have hpsi : K.phase.psi K.σ.vertexTwo (K.σ.vertexTwo +
      (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) * (SolidTorus.planeOf x - K.σ.vertexTwo)) -
      K.phase.psi K.σ.vertexTwo (SolidTorus.planeOf x) =
      -(K.c * planeCrossC K.σ.vertexTwo ((Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) *
        (SolidTorus.planeOf x - K.σ.vertexTwo) - (SolidTorus.planeOf x - K.σ.vertexTwo)) / 2) := by
    simp only [PhaseData.psi, ClosedTriangleGeometryFlatLifts.FlatDatum.phase_c, planeCrossC, add_re, add_im, sub_re, sub_im]
    ring
  have hsub : K.phase.psi K.σ.vertexTwo (K.σ.vertexTwo +
      (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) * (SolidTorus.planeOf x - K.σ.vertexTwo)) =
      K.phase.psi K.σ.vertexTwo (SolidTorus.planeOf x) +
        -(K.c * planeCrossC K.σ.vertexTwo ((Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) *
          (SolidTorus.planeOf x - K.σ.vertexTwo) - (SolidTorus.planeOf x - K.σ.vertexTwo)) / 2) := by
    rw [← hpsi]
    ring
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.sTwo ClosedTriangleGeometryFlatLifts.FlatDatum.betaTwo
  rw [K.apexTwo_screwTwo, h2, hp, hsub]
  have hℓ := K.ℓ_ne
  have hp₂ : (K.σ.p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.p₂_pos.ne'
  field_simp
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.sThree_screwThree (x : ModelCoordinates) :
    K.sThree (K.screwThree x) = K.sThree x - K.q₃ / K.σ.p₃ := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.sThree
  rw [K.two_screwThree]
  have hℓ := K.ℓ_ne
  have hp₃ : (K.σ.p₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.p₃_pos.ne'
  field_simp
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.tubeOne_screwOne (x : ModelCoordinates) : K.tubeOne (K.screwOne x) = K.tubeOne x := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeOne
  rw [K.rotOne_screwOne, K.sOne_screwOne]
  exact tube_rot K.p₁_pos K.bez₁ _ _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.tubeTwo_screwTwo (x : ModelCoordinates) : K.tubeTwo (K.screwTwo x) = K.tubeTwo x := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeTwo
  rw [K.rotTwo_screwTwo, K.sTwo_screwTwo]
  exact tube_rot K.p₂_pos K.bez₂ _ _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.tubeThree_screwThree (x : ModelCoordinates) :
    K.tubeThree (K.screwThree x) = K.tubeThree x := by
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.tubeThree
  rw [K.planeOf_screwThree, K.sThree_screwThree, mul_left_comm]
  have := tube_rot K.p₃_pos K.bez₃ ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * SolidTorus.planeOf x)
    (K.sThree x)
  rw [← mul_assoc] at this ⊢
  exact this

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwOne_mem_discOne {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    SolidTorus.planeOf (K.screwOne x) ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D := by
  change ‖SolidTorus.planeOf (K.screwOne x) - K.σ.vertexOne‖ < _
  rw [K.planeOf_screwOne, add_sub_cancel_left, ThreeManifold.norm_circle_mul]
  exact hd

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_mem_discTwo {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) :
    SolidTorus.planeOf (K.screwTwo x) ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D := by
  change ‖SolidTorus.planeOf (K.screwTwo x) - K.σ.vertexTwo‖ < _
  rw [K.planeOf_screwTwo, add_sub_cancel_left, ThreeManifold.norm_circle_mul]
  exact hd

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_mem_discThree {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    SolidTorus.planeOf (K.screwThree x) ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D := by
  change ‖SolidTorus.planeOf (K.screwThree x)‖ < _
  rw [K.planeOf_screwThree, ThreeManifold.norm_circle_mul]
  exact hd

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.conj_planeOf_screwThree (x : ModelCoordinates) :
    conj (SolidTorus.planeOf (K.screwThree x)) = K.σ.refl 1 (SolidTorus.planeOf x) := by
  rw [K.planeOf_screwThree, map_mul, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg]
  change _ = exp (2 * (K.σ.θ₃ : ℂ) * I) * conj (SolidTorus.planeOf x)
  rw [Circle.coe_exp, Real.eq_pi_div_of_mul_eq_pi K.p₃_pos K.σ.θ₃_mul]
  congr 2
  push_cast
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwThree_mem_discOneMirror {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    SolidTorus.planeOf (K.screwThree x) ∈ ClosedTriangleGeometryFlatDiscs.discOneMirror K.D := by
  rw [ClosedTriangleGeometryFlatDiscs.mem_discOneMirror_iff, K.conj_planeOf_screwThree]
  exact ClosedTriangleGeometryFlatFold.refl_one_mem_discOne K.D hd

end Screws

section Walls

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.liftM_screwThree {y : ModelCoordinates} (hp : SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatPatches.patchOne K.D) :
    K.liftM (K.screwThree y) = K.liftP y := by
  set z := SolidTorus.planeOf y with hz
  have hV : z ∈ K.D.V 1 := ClosedTriangleGeometryFlatPatches.patchOne_subset_V K.D hp
  have hre : 3 / 2 < (K.D.f z).re := hp.2.2.2.2.2.1
  have hfl : K.D.f (K.σ.refl 1 z) = conj (K.D.f z) := f_refl' K.D 1 hV
  have hθ := K.phase.theta_wallOne (z := z) (z' := K.σ.refl 1 z) hre
    (K.psi_vertexOne_refl_one z)
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM ClosedTriangleGeometryFlatLifts.FlatDatum.liftP conjPair
  rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, K.conj_planeOf_screwThree, ← hz, hfl, Complex.conj_conj,
    ClosedTriangleGeometryFlatLifts.reflectMap_two, K.two_screwThree]
  congr 1
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.psiC, hfl, mul_inv, ← Circle.exp_neg, neg_neg, eC, eC, ← Circle.exp_neg, ← Circle.exp_add,
    ClosedTriangleGeometryFlatLifts.FlatDatum.psiC, ← Circle.exp_add]
  congr 1
  have hℓ := K.ℓ_ne
  have hp3 : (K.σ.p₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.p₃_pos.ne'
  have hA : (K.c₀ - (y 2 - K.ℓ * K.q₃ / K.σ.p₃)) / K.ℓ = K.k₁ + K.k₂ + K.k₃ - y 2 / K.ℓ := by
    unfold ClosedTriangleGeometryFlatLifts.FlatDatum.c₀ ClosedTriangleGeometryFlatLifts.FlatDatum.k₃
    field_simp
    ring
  rw [hA]
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.phase_e] at hθ
  linear_combination hθ

def _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwoInv (y : ModelCoordinates) : ModelCoordinates :=
  SolidTorus.ofPlane (conj (K.σ.refl 2 (SolidTorus.planeOf y)))
    (y 2 + K.ℓ * K.q₂ / K.σ.p₂ +
      K.c * planeCrossC K.σ.vertexTwo (SolidTorus.planeOf y - conj (K.σ.refl 2 (SolidTorus.planeOf y))) / 2)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.conj_refl_two (z : ℂ) : conj (K.σ.refl 2 z) =
    K.σ.vertexTwo + (Circle.exp (2 * Real.pi / K.σ.p₂) : ℂ) * (z - K.σ.vertexTwo) := by
  change conj (K.σ.vertexTwo + exp (-(2 * (K.σ.θ₂ : ℂ) * I)) * conj (z - K.σ.vertexTwo)) = _
  rw [map_add, map_mul, Complex.conj_conj, (show conj K.σ.vertexTwo = K.σ.vertexTwo from Complex.conj_ofReal _), ← Complex.exp_conj,
    Circle.coe_exp, Real.eq_pi_div_of_mul_eq_pi K.p₂_pos K.σ.θ₂_mul]
  congr 3
  simp only [map_neg, map_mul, conj_ofReal, conj_I, map_ofNat]
  push_cast
  ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_rotTwoInv (y : ModelCoordinates) : K.screwTwo (K.rotTwoInv y) = y := by
  have hcr := K.conj_refl_two (SolidTorus.planeOf y)
  have hω : (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) * (Circle.exp (2 * Real.pi / K.σ.p₂) : ℂ) =
      1 := by
    rw [← Circle.coe_mul, ← Circle.exp_add, show -2 * Real.pi / K.σ.p₂ + 2 * Real.pi / K.σ.p₂ = 0
      by ring, Circle.exp_zero, Circle.coe_one]
  have hz : (Circle.exp (-2 * Real.pi / K.σ.p₂) : ℂ) *
      (conj (K.σ.refl 2 (SolidTorus.planeOf y)) - K.σ.vertexTwo) = SolidTorus.planeOf y - K.σ.vertexTwo := by
    rw [hcr, add_sub_cancel_left, ← mul_assoc, hω, one_mul]
  apply SolidTorus.modelCoordinates_ext
  · rw [K.planeOf_screwTwo, ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwoInv, SolidTorus.planeOf_ofPlane, hz, add_sub_cancel]
  · have h2 := K.two_screw K.σ.vertexTwo K.pTwo K.q₂ (K.rotTwoInv y)
    rw [K.coe_pTwo] at h2
    change K.screwTwo (K.rotTwoInv y) 2 = _ at h2
    rw [h2, ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwoInv, SolidTorus.planeOf_ofPlane, SolidTorus.ofPlane_apply_two, hz]
    rw [show SolidTorus.planeOf y - K.σ.vertexTwo - (conj (K.σ.refl 2 (SolidTorus.planeOf y)) - K.σ.vertexTwo) =
      SolidTorus.planeOf y - conj (K.σ.refl 2 (SolidTorus.planeOf y)) by ring]
    ring

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_symm (y : ModelCoordinates) : K.screwTwo.symm y = K.rotTwoInv y := by
  conv_lhs => rw [← K.screwTwo_rotTwoInv y]
  exact K.screwTwo.symm_apply_apply _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts.FlatDatum.liftM_rotTwoInv {y : ModelCoordinates} (hp : SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatPatches.patchTwo K.D) :
    K.liftM (K.rotTwoInv y) = K.liftP y := by
  set z := SolidTorus.planeOf y with hz
  have hV : z ∈ K.D.V 2 := ClosedTriangleGeometryFlatPatches.patchTwo_subset_V K.D hp
  have hre1 : -(3 / 2) < (K.D.f z).re := hp.2.2.2.2.2.1
  have hre2 : (K.D.f z).re < 3 / 2 := hp.2.2.2.2.2.2.1
  have hn : normSq (K.D.f z) ≤ 25 / 4 := le_of_lt hp.2.2.2.2.2.2.2.1
  have hfl : K.D.f (K.σ.refl 2 z) = conj (K.D.f z) := f_refl' K.D 2 hV
  obtain ⟨τ, hM⟩ := K.σ.midpoint_refl_two z
  have hθ := K.phase.theta_wallTwo (z := z) (z' := K.σ.refl 2 z) hre1 hre2 hn K.ℓ_ne τ hM
    K.phase_closing
  have hX : planeCrossC K.σ.vertexTwo (z - conj (K.σ.refl 2 z)) =
      2 * planeCrossC K.σ.vertexTwo ((z + K.σ.refl 2 z) / 2) := by
    simp only [planeCrossC, Euclidean.EuclidShape.vertexTwo, ofReal_re, ofReal_im, sub_im, conj_im,
      add_im, div_ofNat_im, sub_re, conj_re, add_re, div_ofNat_re]
    ring
  unfold ClosedTriangleGeometryFlatLifts.FlatDatum.liftM ClosedTriangleGeometryFlatLifts.FlatDatum.liftP conjPair
  rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwoInv, SolidTorus.planeOf_ofPlane, Complex.conj_conj, ← hz, hfl,
    Complex.conj_conj, ClosedTriangleGeometryFlatLifts.reflectMap_two, SolidTorus.ofPlane_apply_two]
  congr 1
  rw [ClosedTriangleGeometryFlatLifts.FlatDatum.psiC, hfl, mul_inv, ← Circle.exp_neg, neg_neg, eC, eC, ← Circle.exp_neg, ← Circle.exp_add,
    ClosedTriangleGeometryFlatLifts.FlatDatum.psiC, ← Circle.exp_add, hX]
  congr 1
  have hℓ := K.ℓ_ne
  have hp2 : (K.σ.p₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr K.p₂_pos.ne'
  have hA : (K.c₀ - (y 2 + K.ℓ * K.q₂ / K.σ.p₂ +
      K.c * (2 * planeCrossC K.σ.vertexTwo ((z + K.σ.refl 2 z) / 2)) / 2)) / K.ℓ =
        K.k₁ - y 2 / K.ℓ - K.c * planeCrossC K.σ.vertexTwo ((z + K.σ.refl 2 z) / 2) / K.ℓ := by
    unfold ClosedTriangleGeometryFlatLifts.FlatDatum.c₀ ClosedTriangleGeometryFlatLifts.FlatDatum.k₂
    field_simp
    ring
  rw [hA]
  simp only [ClosedTriangleGeometryFlatLifts.FlatDatum.phase_k₁, ClosedTriangleGeometryFlatLifts.FlatDatum.phase_c, ClosedTriangleGeometryFlatLifts.FlatDatum.phase_ℓ, ClosedTriangleGeometryFlatLifts.FlatDatum.phase_v₂] at hθ
  linear_combination hθ

end Walls

end FlatDatum

section Moves

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)

theorem flatMap_deck (K : ClosedTriangleGeometryFlatLifts.FlatDatum) (n : ℤ) (x : ModelCoordinates) :
    ClosedTriangleGeometryFlatFold.flatMap C hc h3 K (K.deck n x) = ClosedTriangleGeometryFlatFold.flatMap C hc h3 K x := by
  unfold ClosedTriangleGeometryFlatFold.flatMap
  rw [K.planeOf_deck, K.liftP_deck, K.liftM_deck, K.rotThreeInv_deck,
    K.tubeOne_shift n (K.planeOf_deck n x) (K.div_deck n x),
    K.tubeTwo_shift n (K.planeOf_deck n x) (K.div_deck n x),
    K.tubeThree_shift n (K.planeOf_deck n x) (K.div_deck n x)]

theorem foldRel_deck (K : ClosedTriangleGeometryFlatLifts.FlatDatum) (n : ℤ) {x : ModelCoordinates} (hx : x ∈ ClosedTriangleGeometryFlatFold.flatDomain K) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.deck n x) := by
  refine ⟨K.deck n, K.metric_deck n, rfl, ClosedTriangleGeometryFlatFold.flatDomain K, (ClosedTriangleGeometryFlatFold.flatDomain K).isOpen, hx, subset_rfl,
    fun y hy => ?_, fun y _ => flatMap_deck C hc h3 K n y⟩
  change SolidTorus.planeOf (K.deck n y) ∈ ClosedTriangleGeometryFlatFold.flatBase K
  rw [K.planeOf_deck]
  exact hy

theorem foldRel_screwOne (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwOne x) := by
  have hU : IsOpen (SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discOne K.D) :=
    (ClosedTriangleGeometryFlatDiscs.isOpen_discOne K.D).preimage ScrewGroup.contDiff_planeOf.continuous
  have hsub : SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discOne K.D ⊆ ClosedTriangleGeometryFlatFold.flatDomain K := fun y hy => by
    change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase K
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr hy)))
  refine ⟨K.screwOne, K.metric_screwOne, rfl, _, hU, hd, hsub,
    fun y hy => hsub (K.screwOne_mem_discOne hy), fun y hy => ?_⟩
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 K (K.screwOne_mem_discOne hy), ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 K hy,
    K.tubeOne_screwOne]

theorem foldRel_screwTwo (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates} (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discTwo K.D) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwTwo x) := by
  have hU : IsOpen (SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discTwo K.D) :=
    (ClosedTriangleGeometryFlatDiscs.isOpen_discTwo K.D).preimage ScrewGroup.contDiff_planeOf.continuous
  have hsub : SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discTwo K.D ⊆ ClosedTriangleGeometryFlatFold.flatDomain K := fun y hy => by
    change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase K
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
    exact Or.inl (Or.inr hy)
  refine ⟨K.screwTwo, K.metric_screwTwo, rfl, _, hU, hd, hsub,
    fun y hy => hsub (K.screwTwo_mem_discTwo hy), fun y hy => ?_⟩
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 K (K.screwTwo_mem_discTwo hy), ClosedTriangleGeometryFlatFold.flatMap_of_discTwo C hc h3 K hy,
    K.tubeTwo_screwTwo]

theorem foldRel_screwThree (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discThree K.D) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwThree x) := by
  have hU : IsOpen (SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discThree K.D) :=
    (ClosedTriangleGeometryFlatDiscs.isOpen_discThree K.D).preimage ScrewGroup.contDiff_planeOf.continuous
  have hsub : SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discThree K.D ⊆ ClosedTriangleGeometryFlatFold.flatDomain K := fun y hy => by
    change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase K
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
    exact Or.inr hy
  refine ⟨K.screwThree, K.metric_screwThree, rfl, _, hU, hd, hsub,
    fun y hy => hsub (K.screwThree_mem_discThree hy), fun y hy => ?_⟩
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 K (K.screwThree_mem_discThree hy),
    ClosedTriangleGeometryFlatFold.flatMap_of_discThree C hc h3 K hy, K.tubeThree_screwThree]

theorem foldRel_screwThree_discOne (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {x : ModelCoordinates}
    (hd : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatDiscs.discOne K.D) :
    ClosedTriangleGeometryRelation.FoldRel K.m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain K) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 K) x (K.screwThree x) := by
  have hU : IsOpen (SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatDiscs.discOne K.D) :=
    (ClosedTriangleGeometryFlatDiscs.isOpen_discOne K.D).preimage ScrewGroup.contDiff_planeOf.continuous
  refine ⟨K.screwThree, K.metric_screwThree, rfl, _, hU, hd, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · change SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatFold.flatBase K
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr hy)))
  · change SolidTorus.planeOf (K.screwThree y) ∈ ClosedTriangleGeometryFlatFold.flatBase K
    simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
    exact Or.inl (Or.inl (Or.inr (K.screwThree_mem_discOneMirror hy)))
  · rw [ClosedTriangleGeometryFlatFold.flatMap_of_discOneMirror C hc h3 K (K.screwThree_mem_discOneMirror hy),
      ClosedTriangleGeometryFlatFold.flatMap_of_discOne C hc h3 K hy, ← K.screwThree_symm, Diffeomorph.symm_apply_apply]

end Moves

section PatchMoves

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : BlockCharts.SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)
  (h0 : d.orbChi = 0) (D : (C.closedEuclidShape hc h3 h0).toCompactShape.FoldData)

set_option hygiene false in
local notation "𝒦" => ClosedTriangleGeometryFlatFold.flatDatum C hc h3 h0 D

theorem main_subset_flatBase (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {z : ℂ} (hm : z ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D) :
    z ∈ ClosedTriangleGeometryFlatFold.flatBase K := by
  simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hm))))

theorem conjMain_subset_flatBase (K : ClosedTriangleGeometryFlatLifts.FlatDatum) {z : ℂ} (hm : conj z ∈ ClosedTriangleGeometryFlatPatches.mainSet K.D) :
    z ∈ ClosedTriangleGeometryFlatFold.flatBase K := by
  simp only [ClosedTriangleGeometryFlatFold.flatBase, mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))

theorem foldRel_screwThree_patchOne {x : ModelCoordinates} (hp : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.patchOne (𝒦).D) :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x
      ((𝒦).screwThree x) := by
  have hU : IsOpen (SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatPatches.patchOne (𝒦).D) :=
    (ClosedTriangleGeometryFlatPatches.isOpen_patchOne _).preimage ScrewGroup.contDiff_planeOf.continuous
  have hmain : ∀ {z : ℂ}, z ∈ ClosedTriangleGeometryFlatPatches.patchOne (𝒦).D → z ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D :=
    fun h => Or.inl (Or.inr h)
  have hconj : ∀ {y : ModelCoordinates}, SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatPatches.patchOne (𝒦).D →
      conj (SolidTorus.planeOf ((𝒦).screwThree y)) ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D := fun hy => by
    rw [ClosedTriangleGeometryFlatLifts.FlatDatum.conj_planeOf_screwThree]
    exact hmain (ClosedTriangleGeometryFlatPatches.refl_mem_patchOne _ hy)
  refine ⟨(𝒦).screwThree, (𝒦).metric_screwThree, rfl, _, hU, hp,
    fun y hy => main_subset_flatBase _ (hmain hy),
    fun y hy => conjMain_subset_flatBase _ (hconj hy), fun y hy => ?_⟩
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_conjMain C hc h3 h0 D (hconj hy), ClosedTriangleGeometryFlatFold.flatMap_of_main C hc h3 h0 D (hmain hy),
    (𝒦).liftM_screwThree hy]

theorem foldRel_screwTwoInv_patchTwo {x : ModelCoordinates} (hp : SolidTorus.planeOf x ∈ ClosedTriangleGeometryFlatPatches.patchTwo (𝒦).D) :
    ClosedTriangleGeometryRelation.FoldRel (𝒦).m.coneProfile.metric (ClosedTriangleGeometryFlatFold.flatDomain (𝒦)) (ClosedTriangleGeometryFlatFold.flatMap C hc h3 (𝒦)) x
      ((𝒦).screwTwo.symm x) := by
  have hU : IsOpen (SolidTorus.planeOf ⁻¹' ClosedTriangleGeometryFlatPatches.patchTwo (𝒦).D) :=
    (ClosedTriangleGeometryFlatPatches.isOpen_patchTwo _).preimage ScrewGroup.contDiff_planeOf.continuous
  have hmain : ∀ {z : ℂ}, z ∈ ClosedTriangleGeometryFlatPatches.patchTwo (𝒦).D → z ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D := fun h => Or.inr h
  have hconj : ∀ {y : ModelCoordinates}, SolidTorus.planeOf y ∈ ClosedTriangleGeometryFlatPatches.patchTwo (𝒦).D →
      conj (SolidTorus.planeOf ((𝒦).screwTwo.symm y)) ∈ ClosedTriangleGeometryFlatPatches.mainSet (𝒦).D := fun hy => by
    rw [ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_symm, ClosedTriangleGeometryFlatLifts.FlatDatum.rotTwoInv, SolidTorus.planeOf_ofPlane, Complex.conj_conj]
    exact hmain (ClosedTriangleGeometryFlatPatches.refl_mem_patchTwo _ hy)
  refine ⟨(𝒦).screwTwo.symm, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_symm_eq (g := (𝒦).m.coneProfile.metric) (γ := (𝒦).screwTwo) (𝒦).metric_screwTwo, rfl, _, hU, hp,
    fun y hy => main_subset_flatBase _ (hmain hy),
    fun y hy => conjMain_subset_flatBase _ (hconj hy), fun y hy => ?_⟩
  rw [ClosedTriangleGeometryFlatFold.flatMap_of_conjMain C hc h3 h0 D (hconj hy), ClosedTriangleGeometryFlatFold.flatMap_of_main C hc h3 h0 D (hmain hy),
    ClosedTriangleGeometryFlatLifts.FlatDatum.screwTwo_symm, (𝒦).liftM_rotTwoInv hy]

end PatchMoves

end ClosedTriangleGeometryFlatMoves

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
