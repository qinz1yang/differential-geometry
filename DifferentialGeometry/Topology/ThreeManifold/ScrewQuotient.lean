module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Geometry.Thurston.Models.ConeModel
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension
public import Mathlib.RingTheory.SimpleRing.Principal
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.LinearAlgebra.Complex.FiniteDimensional
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry

namespace Geometry

attribute [local instance] finrank_real_complex_fact'

def planeOf (x : ModelCoordinates) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

@[simp] theorem planeOf_re (x : ModelCoordinates) : (planeOf x).re = x 0 := by
  simp [planeOf]

@[simp] theorem planeOf_im (x : ModelCoordinates) : (planeOf x).im = x 1 := by
  simp [planeOf]

theorem modelCoordinates_ext {x y : ModelCoordinates} (h : planeOf x = planeOf y)
    (h2 : x 2 = y 2) : x = y := by
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [planeOf_re, planeOf_im] at h0 h1
  ext i
  fin_cases i
  exacts [h0, h1, h2]

def ofPlane (w : ℂ) (t : ℝ) : ModelCoordinates := !₂[w.re, w.im, t]

@[simp] theorem planeOf_ofPlane (w : ℂ) (t : ℝ) : planeOf (ofPlane w t) = w := by
  apply Complex.ext <;> simp [ofPlane]

@[simp] theorem ofPlane_apply_two (w : ℂ) (t : ℝ) : ofPlane w t 2 = t := by
  simp [ofPlane]

theorem planeOf_planeRotation (t : ℝ) (x : ModelCoordinates) :
    planeOf (planeRotation t x) = (Circle.exp t : ℂ) * planeOf x := by
  apply Complex.ext
  · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring

theorem planeOf_add_fibreShift (s : ℝ) (x : ModelCoordinates) :
    planeOf (x + fibreShift s) = planeOf x := by
  apply Complex.ext <;> simp

theorem circleExp_mul_circleExp_neg (a : ℝ) (w : ℂ) :
    (Circle.exp a : ℂ) * ((Circle.exp (-a) : ℂ) * w) = w := by
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul]

theorem circleExp_neg_mul_circleExp (a : ℝ) (w : ℂ) :
    (Circle.exp (-a) : ℂ) * ((Circle.exp a : ℂ) * w) = w := by
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
    Circle.coe_one, one_mul]

namespace ScrewGroup

variable {θ ℓ : ℝ}

theorem planeOf_smul (γ : ScrewGroup θ ℓ) (x : ModelCoordinates) :
    planeOf (γ • x) = (Circle.exp (θ * γ.shift) : ℂ) * planeOf x := by
  rw [smul_def, linearPart, translationPart, planeOf_add_fibreShift, planeOf_planeRotation]

def untwist (θ ℓ : ℝ) (x : ModelCoordinates) : ℂ × Circle :=
  ((Circle.exp (-(θ * x 2 / ℓ)) : ℂ) * planeOf x, Circle.exp (2 * Real.pi * x 2 / ℓ))

theorem untwist_smul [Fact (ℓ ≠ 0)] (γ : ScrewGroup θ ℓ) (x : ModelCoordinates) :
    untwist θ ℓ (γ • x) = untwist θ ℓ x := by
  have hℓ : ℓ ≠ 0 := Fact.out
  have h2 := smul_apply_two γ x
  simp only [untwist, h2, planeOf_smul, Prod.mk.injEq]
  constructor
  · rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    rw [show -(θ * (x 2 + ℓ * γ.shift) / ℓ) + θ * γ.shift = -(θ * x 2 / ℓ) by field_simp; ring]
  · rw [show 2 * Real.pi * (x 2 + ℓ * γ.shift) / ℓ =
        2 * Real.pi * x 2 / ℓ + γ.shift * (2 * Real.pi) by field_simp,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem contDiff_circleExp_coe {f : ModelCoordinates → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => (Circle.exp (f x) : ℂ) := by
  simp only [Circle.coe_exp]
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

theorem contDiff_planeOf : ContDiff ℝ ∞ planeOf := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun q : ModelCoordinates => q j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).contDiff
  unfold planeOf
  exact (Complex.ofRealCLM.contDiff.comp (hc 0)).add
    ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const)

theorem contMDiff_untwist :
    ContMDiff (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (untwist θ ℓ) := by
  have h2 : ContDiff ℝ ∞ (fun q : ModelCoordinates => q 2) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff
  refine ContMDiff.prodMk ?_ ?_
  · exact ((contDiff_circleExp_coe ((contDiff_const.mul h2).div_const ℓ).neg).mul
      contDiff_planeOf).contMDiff
  · exact contMDiff_circleExp.comp ((contDiff_const.mul h2).div_const ℓ).contMDiff

def screwPhase (ℓ t : ℝ) : Circle := Circle.exp (2 * Real.pi * t / ℓ)

def screwLiftHeight (ℓ : ℝ) (x₀ : ModelCoordinates) (c : ℂ) : ℝ :=
  x₀ 2 + ℓ * Complex.arg c / (2 * Real.pi)

def untwistLift (θ ℓ : ℝ) (x₀ : ModelCoordinates) (y : ℂ × Circle) : ModelCoordinates :=
  ofPlane
    ((Circle.exp (θ * screwLiftHeight ℓ x₀ (y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) / ℓ) : ℂ) *
      y.1)
    (screwLiftHeight ℓ x₀ (y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle))

theorem contDiffAt_liftChart (x₀ : ModelCoordinates) {z : ℂ × ℂ}
    (hz : z.2 ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => ofPlane
      ((Circle.exp (θ * screwLiftHeight ℓ x₀ z.2 / ℓ) : ℂ) * z.1)
      (screwLiftHeight ℓ x₀ z.2)) z := by
  have hh : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => screwLiftHeight ℓ x₀ z.2) z := by
    unfold screwLiftHeight
    exact contDiffAt_const.add ((contDiffAt_const.mul
      ((DifferentialGeometry.Topology.contDiffAt_arg_of_mem_slitPlane hz).comp z contDiffAt_snd)).div_const _)
  have he : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ =>
      (Circle.exp (θ * screwLiftHeight ℓ x₀ z.2 / ℓ) : ℂ) * z.1) z := by
    simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.contDiffAt.comp z ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((contDiffAt_const.mul hh).div_const ℓ)).mul contDiffAt_const)).mul contDiffAt_fst
  refine contDiffAt_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp z he
  · exact Complex.imCLM.contDiff.contDiffAt.comp z he
  · exact hh

theorem contMDiffAt_untwistLift (x₀ : ModelCoordinates) {y : ℂ × Circle}
    (hy : ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ (untwistLift θ ℓ x₀) y := by
  have hι : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun y : ℂ × Circle => (y.1, ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ))) y := by
    refine contMDiffAt_fst.prodMk_space ?_
    simp only [Circle.coe_mul]
    exact ((contDiff_id.mul contDiff_const).contDiffAt).comp_contMDiffAt
      ((contMDiff_coe_sphere.contMDiffAt).comp y contMDiffAt_snd)
  exact ContDiffAt.comp_contMDiffAt (x := y)
    (f := fun y : ℂ × Circle => (y.1, ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ)))
    (contDiffAt_liftChart (θ := θ) (ℓ := ℓ) x₀ hy) hι

theorem untwist_snd_mul_inv (x₀ x : ModelCoordinates) :
    (untwist θ ℓ x).2 * (screwPhase ℓ (x₀ 2))⁻¹ = Circle.exp (2 * Real.pi * (x 2 - x₀ 2) / ℓ) := by
  simp only [untwist, screwPhase]
  rw [← Circle.exp_neg, ← Circle.exp_add]
  congr 1
  ring

theorem untwistLift_two (x₀ : ModelCoordinates) (y : ℂ × Circle) :
    untwistLift θ ℓ x₀ y 2 = screwLiftHeight ℓ x₀ (y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) := by
  simp [untwistLift]

variable [Fact (ℓ ≠ 0)]

def untwistChart (θ ℓ : ℝ) [Fact (ℓ ≠ 0)] (x₀ : ModelCoordinates) :
    PartialDiffeomorph (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ModelCoordinates (ℂ × Circle) ∞ where
  toFun := untwist θ ℓ
  invFun := untwistLift θ ℓ x₀
  source := {x | |2 * Real.pi * (x 2 - x₀ 2) / ℓ| < Real.pi}
  target := {y | ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  map_source' x hx := by
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |2 * Real.pi * (x 2 - x₀ 2) / ℓ| < Real.pi from hx)
    change (((untwist θ ℓ x).2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [untwist_snd_mul_inv, Complex.mem_slitPlane_iff_arg, Circle.arg_exp h1 h2.le]
    exact ⟨h2.ne, Circle.coe_ne_zero _⟩
  map_target' y hy := by
    have hℓ : ℓ ≠ 0 := Fact.out
    have hy' : ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane := hy
    change |2 * Real.pi * (untwistLift θ ℓ x₀ y 2 - x₀ 2) / ℓ| < Real.pi
    have h1 := Complex.neg_pi_lt_arg ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ)
    have h2 := Complex.arg_lt_pi_iff.2 ((Complex.mem_slitPlane_iff.1 hy').imp le_of_lt id)
    rw [untwistLift_two, abs_lt]
    have he : 2 * Real.pi *
        (screwLiftHeight ℓ x₀ (y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) - x₀ 2) / ℓ =
        Complex.arg ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) := by
      unfold screwLiftHeight
      field_simp
      ring
    rw [he]
    exact ⟨h1, h2⟩
  left_inv' x hx := by
    have hℓ : ℓ ≠ 0 := Fact.out
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |2 * Real.pi * (x 2 - x₀ 2) / ℓ| < Real.pi from hx)
    have hh :
        screwLiftHeight ℓ x₀ ((untwist θ ℓ x).2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) = x 2 := by
      rw [untwist_snd_mul_inv, screwLiftHeight, Circle.arg_exp h1 h2.le]
      field_simp
      ring
    change untwistLift θ ℓ x₀ (untwist θ ℓ x) = x
    apply modelCoordinates_ext
    · rw [untwistLift, planeOf_ofPlane, hh]
      exact circleExp_mul_circleExp_neg _ _
    · rw [untwistLift_two, hh]
  right_inv' y hy := by
    have hℓ : ℓ ≠ 0 := Fact.out
    change untwist θ ℓ (untwistLift θ ℓ x₀ y) = y
    have hh : 2 * Real.pi * screwLiftHeight ℓ x₀ (y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) / ℓ =
        2 * Real.pi * x₀ 2 / ℓ + Complex.arg ((y.2 * (screwPhase ℓ (x₀ 2))⁻¹ : Circle) : ℂ) := by
      unfold screwLiftHeight
      field_simp
    refine Prod.ext ?_ ?_
    · change (Circle.exp (-(θ * untwistLift θ ℓ x₀ y 2 / ℓ)) : ℂ) *
        planeOf (untwistLift θ ℓ x₀ y) = y.1
      rw [untwistLift_two, untwistLift, planeOf_ofPlane]
      exact circleExp_neg_mul_circleExp _ _
    · change Circle.exp (2 * Real.pi * untwistLift θ ℓ x₀ y 2 / ℓ) = y.2
      rw [untwistLift_two, hh, Circle.exp_add, Circle.exp_arg]
      change screwPhase ℓ (x₀ 2) * (y.2 * (screwPhase ℓ (x₀ 2))⁻¹) = y.2
      rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  open_source := by
    have hc : Continuous fun x : ModelCoordinates => x 2 :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).continuous
    exact isOpen_lt (by fun_prop) continuous_const
  open_target := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_snd.mul continuous_const))
  contMDiffOn_toFun := contMDiff_untwist.contMDiffOn
  contMDiffOn_invFun y hy := (contMDiffAt_untwistLift x₀ hy).contMDiffWithinAt

theorem mem_untwistChart_source (x₀ : ModelCoordinates) : x₀ ∈ (untwistChart θ ℓ x₀).source := by
  change |2 * Real.pi * (x₀ 2 - x₀ 2) / ℓ| < Real.pi
  simp [Real.pi_pos]

end ScrewGroup

abbrev ScrewQuotient (θ ℓ : ℝ) : Type :=
  MulAction.orbitRel.Quotient (ScrewGroup θ ℓ) ModelCoordinates

namespace ScrewGroup

variable {θ ℓ : ℝ} [Fact (ℓ ≠ 0)]

def untwistQuotient (θ ℓ : ℝ) [Fact (ℓ ≠ 0)] : ScrewQuotient θ ℓ → ℂ × Circle :=
  Quotient.lift (untwist θ ℓ) fun a b h => by
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
    exact untwist_smul γ b

@[simp] theorem untwistQuotient_mk (x : ModelCoordinates) :
    untwistQuotient θ ℓ (Quotient.mk'' x) = untwist θ ℓ x :=
  rfl

theorem isLocalDiffeomorph_untwistQuotient :
    IsLocalDiffeomorph (𝓡 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (untwistQuotient θ ℓ) := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨Ψ, hx, heq⟩ := MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (G := ScrewGroup θ ℓ) (M := ModelCoordinates) (n := ∞) (𝓡 3) x
  have hΨx : Ψ x = Quotient.mk'' x := (heq hx).symm
  refine ⟨Ψ.symm.trans (untwistChart θ ℓ x), ⟨?_, ?_⟩, fun y hy => ?_⟩
  · rw [← hΨx]
    exact Ψ.toPartialEquiv.map_source hx
  · change Ψ.toPartialEquiv.symm (Quotient.mk'' x) ∈ (untwistChart θ ℓ x).source
    rw [← hΨx, Ψ.toPartialEquiv.left_inv hx]
    exact mem_untwistChart_source x
  · have hy1 : y ∈ Ψ.toPartialEquiv.target := hy.1
    have hy' : y = Quotient.mk'' (Ψ.toPartialEquiv.symm y) := by
      change y = Quotient.mk (MulAction.orbitRel (ScrewGroup θ ℓ) ModelCoordinates) (Ψ.toPartialEquiv.symm y)
      rw [heq (Ψ.toPartialEquiv.map_target hy1), Ψ.toPartialEquiv.right_inv hy1]
    change untwistQuotient θ ℓ y = untwist θ ℓ (Ψ.toPartialEquiv.symm y)
    conv_lhs => rw [hy']
    rfl

theorem bijective_untwistQuotient : Function.Bijective (untwistQuotient θ ℓ) := by
  have hℓ : ℓ ≠ 0 := Fact.out
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    change untwist θ ℓ x = untwist θ ℓ y at h
    simp only [untwist, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hx2 : x 2 = y 2 + ℓ * m := by
      field_simp at hm
      linarith
    apply Quot.sound
    refine MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨⟨m⟩, ?_⟩)
    apply modelCoordinates_ext
    · have h1' := congrArg (fun c => (Circle.exp (θ * x 2 / ℓ) : ℂ) * c) h1
      simp only [circleExp_mul_circleExp_neg] at h1'
      rw [planeOf_smul, h1', ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, hx2]
      rw [show θ * (y 2 + ℓ * m) / ℓ + -(θ * y 2 / ℓ) = θ * m by field_simp; ring]
    · rw [smul_apply_two, hx2]
  · rintro ⟨w, u⟩
    refine ⟨Quotient.mk'' (ofPlane ((Circle.exp (θ * (ℓ * Complex.arg (u : ℂ) / (2 * Real.pi)) / ℓ)
      : ℂ) * w) (ℓ * Complex.arg (u : ℂ) / (2 * Real.pi))), ?_⟩
    rw [untwistQuotient_mk]
    simp only [untwist, planeOf_ofPlane, ofPlane_apply_two, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · exact circleExp_neg_mul_circleExp _ _
    · rw [show 2 * Real.pi * (ℓ * Complex.arg (u : ℂ) / (2 * Real.pi)) / ℓ =
        Complex.arg (u : ℂ) by field_simp]
      exact Circle.exp_arg u

end ScrewGroup

end Geometry

namespace Topology.ScrewQuotient

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.ScrewGroup

def untwistDiffeo (θ ℓ : ℝ) [Fact (ℓ ≠ 0)] :
    ScrewQuotient θ ℓ ≃ₘ⟮𝓡 3, 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ ℂ × Circle :=
  isLocalDiffeomorph_untwistQuotient.diffeomorphOfBijective bijective_untwistQuotient

end Topology.ScrewQuotient

end DifferentialGeometry
