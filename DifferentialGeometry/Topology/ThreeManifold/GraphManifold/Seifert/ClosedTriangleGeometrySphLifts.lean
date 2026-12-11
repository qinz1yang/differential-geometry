module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryFlatLifts
public import DifferentialGeometry.Analysis.Complex.UnitCircle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphTube
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TubeLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ProductLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphApex
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphPolar
public import DifferentialGeometry.Analysis.Complex.Argument
import all Mathlib.Algebra.Algebra.Rat
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Neighborhoods
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphGerms

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate ContDiff Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert






theorem disc_of_sph {σ : CompactShape} (hσ : σ.curv = .spherical) (v z : ℂ) :
    σ.disc v z = discV v z := by
  have he : σ.eps = -1 := by
    unfold CompactShape.eps
    rw [hσ]
    rfl
  simp [CompactShape.disc, discV, he]

theorem rotOne_eq_of_sph {σ : CompactShape} (hσ : σ.curv = .spherical) (z : ℂ) :
    σ.rotOne z = -exp (-((σ.θ₃ : ℂ) * I)) * discV σ.vertexOne z := by
  rw [CompactShape.rotOne, disc_of_sph hσ]
  ring

theorem rotTwo_eq_of_sph {σ : CompactShape} (hσ : σ.curv = .spherical) (z : ℂ) :
    σ.rotTwo z = -exp ((σ.θ₂ : ℂ) * I) * discV σ.vertexTwo z := by
  rw [CompactShape.rotTwo, disc_of_sph hσ]
  ring

theorem discV_conj_of_real {v : ℂ} (hv : conj v = v) (z : ℂ) :
    discV v (conj z) = conj (discV v z) := by
  unfold discV
  rw [map_div₀, map_sub, map_add, map_one, map_mul, conj_conj, hv]

theorem rotTwo_conj_sph {σ : CompactShape} (hσ : σ.curv = .spherical) (z : ℂ) :
    σ.rotTwo (conj z) = exp (2 * (σ.θ₂ : ℂ) * I) * conj (σ.rotTwo z) := by
  have hc : conj (exp ((σ.θ₂ : ℂ) * I)) = exp (-((σ.θ₂ : ℂ) * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have e : exp (2 * (σ.θ₂ : ℂ) * I) * exp (-((σ.θ₂ : ℂ) * I)) = exp ((σ.θ₂ : ℂ) * I) := by
    rw [← exp_add]
    ring_nf
  rw [rotTwo_eq_of_sph hσ, rotTwo_eq_of_sph hσ, discV_conj_of_real (CompactShape.conj_vertexTwo_sph σ),
    map_mul, map_neg, hc]
  linear_combination (conj (discV σ.vertexTwo z)) * e

theorem apexTwoS_conj {σ : CompactShape} (hσ : σ.curv = .spherical) (z : ℂ) :
    CompactShape.sphApexTwo σ (conj z) = conj (CompactShape.sphApexTwo σ z) := by
  unfold CompactShape.sphApexTwo
  have hp : (σ.p₂ : ℂ) ≠ 0 := by
    have : 0 < σ.p₂ := by have := σ.two_le_p₂; omega
    exact_mod_cast this.ne'
  have h2 : exp (2 * (σ.θ₂ : ℂ) * I) ^ σ.p₂ = 1 := by
    rw [← exp_nat_mul]
    have : (σ.p₂ : ℂ) * (2 * (σ.θ₂ : ℂ) * I) = (1 : ℤ) * (2 * Real.pi * I) := by
      rw [CompactShape.θ₂]
      push_cast
      field_simp
    rw [this]
    exact exp_int_mul_two_pi_mul_I 1
  rw [rotTwo_conj_sph hσ, mul_pow, h2, one_mul]
  simp only [map_add, map_neg, map_div₀, map_pow, map_ofNat]

structure SphDatum where
  σ : CompactShape
  hσ : σ.curv = .spherical
  D : σ.FoldData
  q₁ : ℤ
  q₂ : ℤ
  q₃ : ℤ
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ
  b₁ : ℤ
  b₂ : ℤ
  b₃ : ℤ
  bez₁ : (σ.p₁ : ℤ) * b₁ - a₁ * q₁ = 1
  bez₂ : (σ.p₂ : ℤ) * b₂ - a₂ * q₂ = 1
  bez₃ : (σ.p₃ : ℤ) * b₃ - a₃ * q₃ = 1
  ℓ : ℝ
  ℓ_ne : ℓ ≠ 0
  n : ℤ
  period : 2 * Real.pi = n * ℓ
  closing : ℓ * -((q₁ : ℝ) / σ.p₁ + (q₂ : ℝ) / σ.p₂ + (q₃ : ℝ) / σ.p₃) =
    σ.θ₁ + σ.θ₂ + σ.θ₃ - Real.pi

namespace SphDatum

variable (K : SphDatum)

def k₁ : ℝ := (K.q₁ : ℝ) / K.σ.p₁

def k₂ : ℝ := (K.q₂ : ℝ) / K.σ.p₂

def k₃ : ℝ := (K.q₃ : ℝ) / K.σ.p₃

def phase : SphPhaseData := ⟨K.k₁, K.k₂, K.k₃, K.ℓ, K.σ.vertexOne, K.σ.vertexTwo⟩

def c₀ : ℝ := K.ℓ * (K.k₁ + K.k₂)

def psiC (z : ℂ) : Circle := Circle.exp (-(K.phase.theta z (K.D.f z)))

def liftP (x : ModelCoordinates) : ℂ × Circle :=
  (K.D.f (SolidTorus.planeOf x), eC (x 2 / K.ℓ) * K.psiC (SolidTorus.planeOf x))

protected def liftM (x : ModelCoordinates) : ℂ × Circle := conjPair (K.liftP (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x))

def betaHatOne (z : ℂ) : ℝ :=
  -(K.k₂ * phaseArg (-(3 / 2)) (CompactShape.sphApexOne K.σ z) - Real.pi * K.phase.e) / (2 * Real.pi)

def betaHatTwo (z : ℂ) : ℝ := -(K.k₁ * phaseArg (3 / 2) (CompactShape.sphApexTwo K.σ z)) / (2 * Real.pi)

def betaOne (z : ℂ) : ℝ := -psiS K.σ.vertexOne z / K.ℓ + K.betaHatOne z

def betaTwo (z : ℂ) : ℝ := -psiS K.σ.vertexTwo z / K.ℓ + K.betaHatTwo z

def betaThree : ℝ := K.k₃ + K.phase.e / 2

def sOne (x : ModelCoordinates) : ℝ := x 2 / K.ℓ + K.betaOne (SolidTorus.planeOf x)

def sTwo (x : ModelCoordinates) : ℝ := x 2 / K.ℓ + K.betaTwo (SolidTorus.planeOf x)

def sThree (x : ModelCoordinates) : ℝ := x 2 / K.ℓ + K.betaThree

def tubeOne (x : ModelCoordinates) : ℂ × Circle :=
  (K.σ.rotOne (SolidTorus.planeOf x) * (eC (K.a₁ * K.sOne x) : ℂ), eC (K.σ.p₁ * K.sOne x))

def tubeTwo (x : ModelCoordinates) : ℂ × Circle :=
  (K.σ.rotTwo (SolidTorus.planeOf x) * (eC (K.a₂ * K.sTwo x) : ℂ), eC (K.σ.p₂ * K.sTwo x))

def tubeThree (x : ModelCoordinates) : ℂ × Circle :=
  ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * SolidTorus.planeOf x * (eC (K.a₃ * K.sThree x) : ℂ),
    eC (K.σ.p₃ * K.sThree x))

theorem p₁_pos : 0 < K.σ.p₁ := by have := K.σ.two_le_p₁; omega

theorem p₂_pos : 0 < K.σ.p₂ := by have := K.σ.two_le_p₂; omega

theorem p₃_pos : 0 < K.σ.p₃ := by have := K.σ.two_le_p₃; omega

theorem k₁_mul : K.k₁ * K.σ.p₁ = K.q₁ := by
  rw [k₁, div_mul_cancel₀ _ (by exact_mod_cast K.p₁_pos.ne')]

theorem k₂_mul : K.k₂ * K.σ.p₂ = K.q₂ := by
  rw [k₂, div_mul_cancel₀ _ (by exact_mod_cast K.p₂_pos.ne')]

theorem k₃_mul : K.k₃ * K.σ.p₃ = K.q₃ := by
  rw [k₃, div_mul_cancel₀ _ (by exact_mod_cast K.p₃_pos.ne')]

@[simp] theorem phase_k₁ : K.phase.k₁ = K.k₁ := rfl

@[simp] theorem phase_k₂ : K.phase.k₂ = K.k₂ := rfl

@[simp] theorem phase_k₃ : K.phase.k₃ = K.k₃ := rfl

@[simp] theorem phase_ℓ : K.phase.ℓ = K.ℓ := rfl

@[simp] theorem phase_v₁ : K.phase.v₁ = K.σ.vertexOne := rfl

@[simp] theorem phase_v₂ : K.phase.v₂ = K.σ.vertexTwo := rfl

theorem phase_e : K.phase.e = -(K.k₁ + K.k₂ + K.k₃) := rfl

theorem θ₁_mul : K.σ.θ₁ * K.σ.p₁ = Real.pi := by
  rw [CompactShape.θ₁, div_mul_cancel₀ _ (by exact_mod_cast K.p₁_pos.ne')]

theorem θ₂_mul : K.σ.θ₂ * K.σ.p₂ = Real.pi := by
  rw [CompactShape.θ₂, div_mul_cancel₀ _ (by exact_mod_cast K.p₂_pos.ne')]

theorem θ₃_mul : K.σ.θ₃ * K.σ.p₃ = Real.pi := by
  rw [CompactShape.θ₃, div_mul_cancel₀ _ (by exact_mod_cast K.p₃_pos.ne')]

theorem closing_phase : K.ℓ * K.phase.e = K.σ.θ₁ + K.σ.θ₂ + K.σ.θ₃ - Real.pi := by
  rw [phase_e, ← K.closing]
  rfl

theorem liftP_eq_seamFwd_tubeOne {x : ModelCoordinates}
    (hf : K.D.f (SolidTorus.planeOf x) = CompactShape.sphApexOne K.σ (SolidTorus.planeOf x))
    (hn : ‖K.σ.rotOne (SolidTorus.planeOf x)‖ ^ K.σ.p₁ ≤ 1)
    (hs : K.σ.rotOne (SolidTorus.planeOf x) ≠ 0 ∧ -(K.σ.θ₁ / 2) < arg (K.σ.rotOne (SolidTorus.planeOf x)) ∧
      arg (K.σ.rotOne (SolidTorus.planeOf x)) < 3 * K.σ.θ₁ / 2) :
    K.liftP x = seamFwd ((3 / 2 : ℝ) : ℂ) K.σ.p₁ K.σ.p₁ K.q₁ K.a₁ K.b₁ (K.tubeOne x) := by
  obtain ⟨hne, h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := Complex.mul_arg_bounds K.θ₁_mul h1 h2
  set z := SolidTorus.planeOf x with hz
  set η := K.σ.rotOne z with hη
  have hap := seamFwd_apex (c := ((3 / 2 : ℝ) : ℂ)) (P := K.σ.p₁) (p := K.σ.p₁) (q := K.q₁)
    (a := K.a₁) (b := K.b₁) K.bez₁ rfl η hne (K.sOne x)
  have hfz : K.D.f z = 3 / 2 + η ^ K.σ.p₁ / 2 := hf
  have hθ := K.phase.theta_vertexOne (z := z) hfz hne hn b1 b2.le
  unfold tubeOne
  change _ = seamFwd ((3 / 2 : ℝ) : ℂ) K.σ.p₁ K.σ.p₁ K.q₁ K.a₁ K.b₁
    (η * (Circle.exp (2 * Real.pi * (K.a₁ * K.sOne x)) : ℂ),
      Circle.exp (2 * Real.pi * (K.σ.p₁ * K.sOne x)))
  rw [hap]
  unfold liftP
  rw [← hz]
  congr 1
  · rw [hfz]
    push_cast
    ring
  have hapex : CompactShape.sphApexOne K.σ z = 3 / 2 + η ^ K.σ.p₁ / 2 := rfl
  rw [psiC, hθ, hfz, show ∀ z : ℂ, unitOf z = Complex.unitOf z from fun z => rfl, Complex.unitOf_zpow_eq_exp_arg hne, eC, ← Circle.exp_add, ← Circle.exp_add]
  congr 1
  have hk := K.k₁_mul
  have hℓ := K.ℓ_ne
  simp only [sOne, betaOne, betaHatOne, ← hz, hapex, phase_k₁, phase_k₂, phase_ℓ, phase_v₁]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (-(K.ℓ * arg η)) * hk

theorem liftP_eq_seamFwd_tubeTwo {x : ModelCoordinates}
    (hf : K.D.f (SolidTorus.planeOf x) = CompactShape.sphApexTwo K.σ (SolidTorus.planeOf x))
    (hn : ‖K.σ.rotTwo (SolidTorus.planeOf x)‖ ^ K.σ.p₂ ≤ 1)
    (hs : K.σ.rotTwo (SolidTorus.planeOf x) ≠ 0 ∧ -(K.σ.θ₂ / 2) < arg (K.σ.rotTwo (SolidTorus.planeOf x)) ∧
      arg (K.σ.rotTwo (SolidTorus.planeOf x)) < 3 * K.σ.θ₂ / 2) :
    K.liftP x = seamFwd ((-(3 / 2) : ℝ) : ℂ) K.σ.p₂ K.σ.p₂ K.q₂ K.a₂ K.b₂ (K.tubeTwo x) := by
  obtain ⟨hne, h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := Complex.mul_arg_bounds K.θ₂_mul h1 h2
  set z := SolidTorus.planeOf x with hz
  set η := K.σ.rotTwo z with hη
  have hap := seamFwd_apex (c := ((-(3 / 2) : ℝ) : ℂ)) (P := K.σ.p₂) (p := K.σ.p₂) (q := K.q₂)
    (a := K.a₂) (b := K.b₂) K.bez₂ rfl η hne (K.sTwo x)
  have hfz : K.D.f z = -(3 / 2) + η ^ K.σ.p₂ / 2 := hf
  have hθ := K.phase.theta_vertexTwo (z := z) hfz hne hn b1 b2.le
  unfold tubeTwo
  change _ = seamFwd ((-(3 / 2) : ℝ) : ℂ) K.σ.p₂ K.σ.p₂ K.q₂ K.a₂ K.b₂
    (η * (Circle.exp (2 * Real.pi * (K.a₂ * K.sTwo x)) : ℂ),
      Circle.exp (2 * Real.pi * (K.σ.p₂ * K.sTwo x)))
  rw [hap]
  unfold liftP
  rw [← hz]
  congr 1
  · rw [hfz]
    push_cast
    ring
  have hapex : CompactShape.sphApexTwo K.σ z = -(3 / 2) + η ^ K.σ.p₂ / 2 := rfl
  rw [psiC, hθ, hfz, show ∀ z : ℂ, unitOf z = Complex.unitOf z from fun z => rfl, Complex.unitOf_zpow_eq_exp_arg hne, eC, ← Circle.exp_add, ← Circle.exp_add]
  congr 1
  have hk := K.k₂_mul
  have hℓ := K.ℓ_ne
  simp only [sTwo, betaTwo, betaHatTwo, ← hz, hapex, phase_k₁, phase_k₂, phase_ℓ, phase_v₂]
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination (-(K.ℓ * arg η)) * hk

theorem liftP_eq_outerFwd_tubeThree {x : ModelCoordinates}
    (hf : K.D.f (SolidTorus.planeOf x) = DifferentialGeometry.Geometry.Euclidean.compactOuterGerm K.σ.p₃ (SolidTorus.planeOf x))
    (hn9 : 9 ≤ normSq (K.D.f (SolidTorus.planeOf x))) (hzp : ‖SolidTorus.planeOf x‖ ^ K.σ.p₃ < 7)
    (hs : SolidTorus.planeOf x ≠ 0 ∧ -(K.σ.θ₃ / 2) < arg (SolidTorus.planeOf x) ∧ arg (SolidTorus.planeOf x) < 3 * K.σ.θ₃ / 2) :
    K.liftP x = outerFwd K.σ.p₃ K.σ.p₃ K.q₃ K.a₃ K.b₃ (K.tubeThree x) := by
  obtain ⟨hne, h1, h2⟩ := hs
  obtain ⟨b1, b2⟩ := Complex.mul_arg_bounds K.θ₃_mul h1 h2
  set z := SolidTorus.planeOf x with hz
  have hap := outerFwd_apex (P := K.σ.p₃) (p := K.σ.p₃) (q := K.q₃) (a := K.a₃) (b := K.b₃)
    K.bez₃ K.p₃_pos.ne' rfl z hne (K.sThree x)
  have hθ := K.phase.theta_outer (z := z) hn9
  have hφ := phaseArg_compactOuterGerm hne hzp b1.le b2
  unfold tubeThree
  change _ = outerFwd K.σ.p₃ K.σ.p₃ K.q₃ K.a₃ K.b₃
    ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * z *
      (Circle.exp (2 * Real.pi * (K.a₃ * K.sThree x)) : ℂ),
      Circle.exp (2 * Real.pi * (K.σ.p₃ * K.sThree x)))
  rw [hap]
  unfold liftP
  rw [← hz]
  congr 1
  rw [psiC, hθ, hf, hφ, show ∀ z : ℂ, unitOf z = Complex.unitOf z from fun z => rfl, Complex.unitOf_zpow_eq_exp_arg hne, eC, ← Circle.exp_add,
    ← Circle.exp_add, ← Circle.exp_add]
  congr 1
  have hk := K.k₃_mul
  have hℓ := K.ℓ_ne
  have hp3 : (K.σ.p₃ : ℝ) ≠ 0 := by exact_mod_cast K.p₃_pos.ne'
  simp only [sThree, betaThree, phase_k₃, phase_e]
  push_cast
  field_simp
  linear_combination (-(Real.pi * K.ℓ) - K.σ.p₃ * K.ℓ * arg z) * hk

theorem tubeOne_eq_sphTube (x : ModelCoordinates) :
    K.tubeOne x = sphTube K.σ.vertexOne (-exp (-((K.σ.θ₃ : ℂ) * I))) K.a₁ K.σ.p₁ K.ℓ
      (fun z => -psiS K.σ.vertexOne z / K.ℓ + K.betaHatOne z) x := by
  unfold tubeOne sphTube sphTubeS
  rw [rotOne_eq_of_sph K.hσ]
  rfl

theorem tubeTwo_eq_sphTube (x : ModelCoordinates) :
    K.tubeTwo x = sphTube K.σ.vertexTwo (-exp ((K.σ.θ₂ : ℂ) * I)) K.a₂ K.σ.p₂ K.ℓ
      (fun z => -psiS K.σ.vertexTwo z / K.ℓ + K.betaHatTwo z) x := by
  unfold tubeTwo sphTube sphTubeS
  rw [rotTwo_eq_of_sph K.hσ]
  rfl

theorem psi_vertexTwo_conj {z : ℂ} (hz : 1 + conj K.σ.vertexTwo * z ∈ slitPlane) :
    psiS K.σ.vertexTwo (conj z) = -psiS K.σ.vertexTwo z :=
  psiS_conj_of_real (CompactShape.conj_vertexTwo_sph K.σ) hz

theorem psi_vertexOne_refl_one {z : ℂ} (hz : 1 + conj K.σ.vertexOne * z ∈ slitPlane) :
    psiS K.σ.vertexOne (K.σ.refl 1 z) = -psiS K.σ.vertexOne z :=
  psiS_refl_one (r := K.σ.sideTan K.σ.θ₁ K.σ.θ₃ K.σ.θ₂) rfl hz

theorem liftM_eq_liftP {x : ModelCoordinates} (hV : SolidTorus.planeOf x ∈ K.D.V 0)
    (hre : (K.D.f (SolidTorus.planeOf x)).re < -(3 / 2))
    (hz : 1 + conj K.σ.vertexTwo * SolidTorus.planeOf x ∈ slitPlane) : K.liftM x = K.liftP x := by
  set z := SolidTorus.planeOf x with hzdef
  have hfl : K.D.f (conj z) = conj (K.D.f z) := K.D.f_refl 0 z hV
  have hθ := K.phase.theta_wallZero (z := z) (z' := conj z) hre (K.psi_vertexTwo_conj hz)
  unfold SphDatum.liftM liftP conjPair
  rw [ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ← hzdef, hfl, Complex.conj_conj, ClosedTriangleGeometryFlatLifts.reflectMap_two]
  congr 1
  rw [psiC, hfl, mul_inv, ← Circle.exp_neg, neg_neg, eC, eC, ← Circle.exp_neg, ← Circle.exp_add,
    psiC, ← Circle.exp_add]
  congr 1
  have hℓ := K.ℓ_ne
  simp only [c₀, phase_k₁, phase_k₂] at hθ ⊢
  field_simp
  linear_combination K.ℓ * hθ

theorem betaTwo_conj {z : ℂ} (hre : (CompactShape.sphApexTwo K.σ z).re < 3 / 2)
    (hz : 1 + conj K.σ.vertexTwo * z ∈ slitPlane) :
    K.betaTwo (conj z) = -K.betaTwo z - K.k₁ := by
  have ha : CompactShape.sphApexTwo K.σ (conj z) = conj (CompactShape.sphApexTwo K.σ z) := apexTwoS_conj K.hσ z
  simp only [betaTwo, betaHatTwo, ha, phaseArg_conj_of_gt hre, K.psi_vertexTwo_conj hz]
  have hℓ := K.ℓ_ne
  field_simp
  ring

theorem betaOne_refl_one {z : ℂ} (hre : -(3 / 2) < (CompactShape.sphApexOne K.σ z).re)
    (hz : 1 + conj K.σ.vertexOne * z ∈ slitPlane) :
    K.betaOne (K.σ.refl 1 z) = -K.betaOne z + K.phase.e := by
  have ha : CompactShape.sphApexOne K.σ (K.σ.refl 1 z) = conj (CompactShape.sphApexOne K.σ z) := CompactShape.sphApexOne_refl_one K.hσ z
  simp only [betaOne, betaHatOne, ha, phaseArg_conj_of_lt hre, K.psi_vertexOne_refl_one hz]
  have hℓ := K.ℓ_ne
  field_simp
  ring

theorem conjPair_tubeTwo_reflect {x : ModelCoordinates}
    (hre : (CompactShape.sphApexTwo K.σ (SolidTorus.planeOf x)).re < 3 / 2)
    (hz : 1 + conj K.σ.vertexTwo * SolidTorus.planeOf x ∈ slitPlane) :
    conjPair (K.tubeTwo (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) = K.tubeTwo x := by
  set z := SolidTorus.planeOf x with hzdef
  have hβ := K.betaTwo_conj hre hz
  have hk := K.k₂_mul
  have hℓ := K.ℓ_ne
  have hθp := Real.eq_pi_div_of_mul_eq_pi K.p₂_pos K.θ₂_mul
  have hsum : K.sTwo (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = -K.sTwo x + K.k₂ := by
    simp only [sTwo, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ClosedTriangleGeometryFlatLifts.reflectMap_two, ← hzdef, hβ, c₀]
    field_simp
    ring
  unfold tubeTwo conjPair
  rw [hsum, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ← hzdef]
  apply Prod.ext
  · change conj (K.σ.rotTwo (conj z) * (eC (K.a₂ * (-K.sTwo x + K.k₂)) : ℂ)) =
      K.σ.rotTwo z * (eC (K.a₂ * K.sTwo x) : ℂ)
    have hr : K.σ.rotTwo (conj z) = exp (2 * (K.σ.θ₂ : ℂ) * I) * conj (K.σ.rotTwo z) :=
      rotTwo_conj_sph K.hσ z
    have e1 : conj (exp (2 * (K.σ.θ₂ : ℂ) * I)) = (Circle.exp (-(2 * K.σ.θ₂)) : ℂ) := by
      rw [Circle.coe_exp, ← Complex.exp_conj]
      congr 1
      rw [map_mul, map_mul, conj_I, conj_ofReal, map_ofNat]
      push_cast
      ring
    rw [hr, map_mul, map_mul, Complex.conj_conj, e1, ← Circle.coe_inv_eq_conj, ← eC_neg]
    have key : Circle.exp (-(2 * K.σ.θ₂)) * eC (-(K.a₂ * (-K.sTwo x + K.k₂))) =
        eC (K.a₂ * K.sTwo x) := by
      rw [eC, eC, ← Circle.exp_add]
      have hb : ((K.σ.p₂ : ℝ) * K.b₂ - K.a₂ * K.q₂) = 1 := by exact_mod_cast K.bez₂
      have : -(2 * K.σ.θ₂) + 2 * Real.pi * -(K.a₂ * (-K.sTwo x + K.k₂)) =
          2 * Real.pi * (K.a₂ * K.sTwo x) + ((-K.b₂ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hθp, k₂]
        have hp0 : (K.σ.p₂ : ℝ) ≠ 0 := by exact_mod_cast K.p₂_pos.ne'
        push_cast
        field_simp
        linear_combination hb
      rw [this, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    have := congrArg (fun w : Circle => (w : ℂ) * K.σ.rotTwo z) key
    simp only [Circle.coe_mul] at this
    linear_combination this
  · change (eC (K.σ.p₂ * (-K.sTwo x + K.k₂)))⁻¹ = eC (K.σ.p₂ * K.sTwo x)
    rw [← eC_neg]
    have : -(K.σ.p₂ * (-K.sTwo x + K.k₂)) = K.σ.p₂ * K.sTwo x + ((-K.q₂ : ℤ) : ℝ) := by
      push_cast
      linear_combination -hk
    rw [this, eC_add, eC_int, mul_one]

theorem conjPair_tubeThree_reflect (x : ModelCoordinates) :
    conjPair (K.tubeThree (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) = K.tubeThree x := by
  have hk := K.k₃_mul
  have hℓ := K.ℓ_ne
  have hsum : K.sThree (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = -K.sThree x + K.k₃ := by
    simp only [sThree, betaThree, ClosedTriangleGeometryFlatLifts.reflectMap_two, c₀, phase_e]
    field_simp
    ring
  unfold tubeThree conjPair
  rw [hsum, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]
  apply Prod.ext
  · change conj ((Circle.exp (Real.pi / K.σ.p₃) : ℂ) * conj (SolidTorus.planeOf x) *
      (eC (K.a₃ * (-K.sThree x + K.k₃)) : ℂ)) =
      (Circle.exp (Real.pi / K.σ.p₃) : ℂ) * SolidTorus.planeOf x * (eC (K.a₃ * K.sThree x) : ℂ)
    rw [map_mul, map_mul, Complex.conj_conj, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj,
      ← Circle.exp_neg, ← eC_neg]
    have key : Circle.exp (-(Real.pi / K.σ.p₃)) * eC (-(K.a₃ * (-K.sThree x + K.k₃))) =
        Circle.exp (Real.pi / K.σ.p₃) * eC (K.a₃ * K.sThree x) := by
      rw [eC, eC, ← Circle.exp_add, ← Circle.exp_add]
      have hb : ((K.σ.p₃ : ℝ) * K.b₃ - K.a₃ * K.q₃) = 1 := by exact_mod_cast K.bez₃
      have : -(Real.pi / K.σ.p₃) + 2 * Real.pi * -(K.a₃ * (-K.sThree x + K.k₃)) =
          (Real.pi / K.σ.p₃ + 2 * Real.pi * (K.a₃ * K.sThree x)) +
            ((-K.b₃ : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [k₃]
        have hp0 : (K.σ.p₃ : ℝ) ≠ 0 := by exact_mod_cast K.p₃_pos.ne'
        push_cast
        field_simp
        linear_combination 2 * hb
      rw [this, Circle.exp_add _ (((-K.b₃ : ℤ) : ℝ) * (2 * Real.pi)), Circle.exp_int_mul_two_pi,
        mul_one]
    have := congrArg (fun w : Circle => (w : ℂ) * SolidTorus.planeOf x) key
    simp only [Circle.coe_mul] at this
    linear_combination this
  · change (eC (K.σ.p₃ * (-K.sThree x + K.k₃)))⁻¹ = eC (K.σ.p₃ * K.sThree x)
    rw [← eC_neg]
    have : -(K.σ.p₃ * (-K.sThree x + K.k₃)) = K.σ.p₃ * K.sThree x + ((-K.q₃ : ℤ) : ℝ) := by
      push_cast
      linear_combination -hk
    rw [this, eC_add, eC_int, mul_one]

def rotThreeInv (x : ModelCoordinates) : ModelCoordinates :=
  SolidTorus.ofPlane (K.σ.refl 1 (conj (SolidTorus.planeOf x))) (x 2 + K.ℓ * K.k₃)

theorem conjPair_tubeOne_reflect {x : ModelCoordinates}
    (hre : -(3 / 2) < (CompactShape.sphApexOne K.σ (conj (SolidTorus.planeOf x))).re)
    (hz : 1 + conj K.σ.vertexOne * conj (SolidTorus.planeOf x) ∈ slitPlane) :
    conjPair (K.tubeOne (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x)) = K.tubeOne (K.rotThreeInv x) := by
  set w := conj (SolidTorus.planeOf x) with hw
  have hβ := K.betaOne_refl_one hre hz
  have hℓ := K.ℓ_ne
  have hsum : K.sOne (ClosedTriangleGeometryFlatLifts.reflectMap K.c₀ x) = -K.sOne (K.rotThreeInv x) := by
    simp only [sOne, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ClosedTriangleGeometryFlatLifts.reflectMap_two, rotThreeInv, SolidTorus.planeOf_ofPlane,
      SolidTorus.ofPlane_apply_two, ← hw, hβ, c₀, phase_e]
    field_simp
    ring
  unfold tubeOne conjPair
  rw [hsum, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap, ← hw]
  apply Prod.ext
  · change conj (K.σ.rotOne w * (eC (K.a₁ * -K.sOne (K.rotThreeInv x)) : ℂ)) =
      K.σ.rotOne (SolidTorus.planeOf (K.rotThreeInv x)) * (eC (K.a₁ * K.sOne (K.rotThreeInv x)) : ℂ)
    rw [map_mul, ← Circle.coe_inv_eq_conj, ← eC_neg, rotThreeInv, SolidTorus.planeOf_ofPlane, ← hw,
      CompactShape.rotOne_refl_one_sph K.hσ]
    congr 3
    ring
  · change (eC (K.σ.p₁ * -K.sOne (K.rotThreeInv x)))⁻¹ = eC (K.σ.p₁ * K.sOne (K.rotThreeInv x))
    rw [← eC_neg]
    congr 1
    ring

section Smooth

theorem contDiffOn_rotOne {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj K.σ.vertexOne * z ≠ 0) : ContDiffOn ℝ ∞ K.σ.rotOne O := by
  have h : ContDiffOn ℂ ∞ (fun z => -exp (-((K.σ.θ₃ : ℂ) * I)) * discV K.σ.vertexOne z) O :=
    ((differentiableOn_discV _ hOv).const_mul _).contDiffOn hO
  have e : K.σ.rotOne = fun z => -exp (-((K.σ.θ₃ : ℂ) * I)) * discV K.σ.vertexOne z :=
    funext (rotOne_eq_of_sph K.hσ)
  rw [e]
  exact h.restrict_scalars ℝ

theorem contDiffOn_rotTwo {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj K.σ.vertexTwo * z ≠ 0) : ContDiffOn ℝ ∞ K.σ.rotTwo O := by
  have h : ContDiffOn ℂ ∞ (fun z => -exp ((K.σ.θ₂ : ℂ) * I) * discV K.σ.vertexTwo z) O :=
    ((differentiableOn_discV _ hOv).const_mul _).contDiffOn hO
  have e : K.σ.rotTwo = fun z => -exp ((K.σ.θ₂ : ℂ) * I) * discV K.σ.vertexTwo z :=
    funext (rotTwo_eq_of_sph K.hσ)
  rw [e]
  exact h.restrict_scalars ℝ

theorem contDiffOn_betaOne {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj K.σ.vertexOne * z ∈ slitPlane)
    (hre : ∀ z ∈ O, -(3 / 2) < (CompactShape.sphApexOne K.σ z).re) : ContDiffOn ℝ ∞ K.betaOne O := by
  intro z hz
  have hrot := (K.contDiffOn_rotOne hO fun w hw => slitPlane_ne_zero (hOv w hw)).contDiffAt
    (hO.mem_nhds hz)
  have hap : ContDiffAt ℝ ∞ (CompactShape.sphApexOne K.σ) z :=
    contDiffAt_const.add ((hrot.pow _).div_const _)
  have hph := (contDiffAt_phaseArg (c := -(3 / 2)) (mem_phaseDomain_of_re_ne
    (ne_of_gt (hre z hz)))).comp z hap
  have hψ := contDiffAt_psiS K.σ.vertexOne (hOv z hz)
  exact (((hψ.neg).div_const _).add
    (((contDiffAt_const.mul hph).sub contDiffAt_const).neg.div_const _)).contDiffWithinAt

theorem contDiffOn_betaTwo {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj K.σ.vertexTwo * z ∈ slitPlane)
    (hre : ∀ z ∈ O, (CompactShape.sphApexTwo K.σ z).re < 3 / 2) : ContDiffOn ℝ ∞ K.betaTwo O := by
  intro z hz
  have hrot := (K.contDiffOn_rotTwo hO fun w hw => slitPlane_ne_zero (hOv w hw)).contDiffAt
    (hO.mem_nhds hz)
  have hap : ContDiffAt ℝ ∞ (CompactShape.sphApexTwo K.σ) z :=
    contDiffAt_const.add ((hrot.pow _).div_const _)
  have hph := (contDiffAt_phaseArg (c := 3 / 2) (mem_phaseDomain_of_re_ne
    (ne_of_lt (hre z hz)))).comp z hap
  have hψ := contDiffAt_psiS K.σ.vertexTwo (hOv z hz)
  exact (((hψ.neg).div_const _).add
    ((contDiffAt_const.mul hph).neg.div_const _)).contDiffWithinAt

theorem isLocalDiffeomorphAt_tubeOne {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj K.σ.vertexOne * z ∈ slitPlane)
    (hre : ∀ z ∈ O, -(3 / 2) < (CompactShape.sphApexOne K.σ z).re) {x : ModelCoordinates}
    (hx : SolidTorus.planeOf x ∈ O) : IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.tubeOne x := by
  have hμ : -exp (-((K.σ.θ₃ : ℂ) * I)) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hβ : ContDiffOn ℝ ∞ (fun z => -psiS K.σ.vertexOne z / K.ℓ + K.betaHatOne z) O :=
    K.contDiffOn_betaOne hO hOv hre
  have h := isLocalDiffeomorphAt_sphTube hμ K.a₁ K.p₁_pos.ne' K.ℓ_ne hO
    (fun z hz => slitPlane_ne_zero (hOv z hz)) hβ hx
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) h
  exact K.tubeOne_eq_sphTube y

theorem isLocalDiffeomorphAt_tubeTwo {O : Set ℂ} (hO : IsOpen O)
    (hOv : ∀ z ∈ O, 1 + conj K.σ.vertexTwo * z ∈ slitPlane)
    (hre : ∀ z ∈ O, (CompactShape.sphApexTwo K.σ z).re < 3 / 2) {x : ModelCoordinates}
    (hx : SolidTorus.planeOf x ∈ O) : IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.tubeTwo x := by
  have hμ : -exp ((K.σ.θ₂ : ℂ) * I) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hβ : ContDiffOn ℝ ∞ (fun z => -psiS K.σ.vertexTwo z / K.ℓ + K.betaHatTwo z) O :=
    K.contDiffOn_betaTwo hO hOv hre
  have h := isLocalDiffeomorphAt_sphTube hμ K.a₂ K.p₂_pos.ne' K.ℓ_ne hO
    (fun z hz => slitPlane_ne_zero (hOv z hz)) hβ hx
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) h
  exact K.tubeTwo_eq_sphTube y

theorem isLocalDiffeomorphAt_tubeThree (x : ModelCoordinates) :
    IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.tubeThree x := by
  have hμ : (Circle.exp (Real.pi / K.σ.p₃) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.isLocalDiffeomorphAt_flatTubeLift hμ 0 K.a₃ K.p₃_pos.ne' K.ℓ_ne
    (β := fun _ => K.betaThree) isOpen_univ contDiffOn_const (mem_univ (SolidTorus.planeOf x))
  refine DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_) h
  simp only [tubeThree, sThree, sub_zero]

theorem contMDiffOn_psiC {O : Set ℂ} (hOU : O ⊆ K.D.U)
    (hph : ∀ z ∈ O, K.D.f z ∈ phaseDomain (3 / 2) ∧ K.D.f z ∈ phaseDomain (-(3 / 2)) ∧
      (K.D.f z ∈ phaseDomain 0 ∨ normSq (K.D.f z) < 121 / 16))
    (h1 : ∀ z ∈ O, 1 + conj K.σ.vertexOne * z ∈ slitPlane)
    (h2 : ∀ z ∈ O, 1 + conj K.σ.vertexTwo * z ∈ slitPlane) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ K.psiC O := by
  intro z hz
  have hf : ContDiffAt ℝ ∞ K.D.f z :=
    K.D.contDiffOn_f.contDiffAt (K.D.isOpen_U.mem_nhds (hOU hz))
  obtain ⟨p1, p2, p3⟩ := hph z hz
  have hθ := K.phase.contDiffAt_theta (z₀ := z) p1 p2 p3 (h1 z hz) (h2 z hz)
  have hc : ContDiffAt ℝ ∞ (fun w => -(K.phase.theta w (K.D.f w))) z :=
    (hθ.comp z (contDiffAt_id.prodMk hf)).neg
  exact (contMDiff_circleExp.contMDiffAt.comp z hc.contMDiffAt).contMDiffWithinAt

theorem isLocalDiffeomorphAt_liftP {O : Set ℂ} (hO : IsOpen O) (hOU : O ⊆ K.D.U)
    (hph : ∀ z ∈ O, K.D.f z ∈ phaseDomain (3 / 2) ∧ K.D.f z ∈ phaseDomain (-(3 / 2)) ∧
      (K.D.f z ∈ phaseDomain 0 ∨ normSq (K.D.f z) < 121 / 16))
    (h1 : ∀ z ∈ O, 1 + conj K.σ.vertexOne * z ∈ slitPlane)
    (h2 : ∀ z ∈ O, 1 + conj K.σ.vertexTwo * z ∈ slitPlane)
    (hv : ∀ z ∈ O, z ≠ K.σ.vertexOne ∧ z ≠ K.σ.vertexTwo) {x : ModelCoordinates}
    (hx : SolidTorus.planeOf x ∈ O) : IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.liftP x :=
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.isLocalDiffeomorphAt_flatBaseLift hO (K.D.contDiffOn_f.mono hOU)
    (K.contMDiffOn_psiC hOU hph h1 h2) K.ℓ_ne hx
    (K.D.det_fderiv_pos _ (hOU hx) (hv _ hx).1 (hv _ hx).2).ne'

theorem isLocalDiffeomorphAt_liftM {O : Set ℂ} (hO : IsOpen O) (hOU : O ⊆ K.D.U)
    (hph : ∀ z ∈ O, K.D.f z ∈ phaseDomain (3 / 2) ∧ K.D.f z ∈ phaseDomain (-(3 / 2)) ∧
      (K.D.f z ∈ phaseDomain 0 ∨ normSq (K.D.f z) < 121 / 16))
    (h1 : ∀ z ∈ O, 1 + conj K.σ.vertexOne * z ∈ slitPlane)
    (h2 : ∀ z ∈ O, 1 + conj K.σ.vertexTwo * z ∈ slitPlane)
    (hv : ∀ z ∈ O, z ≠ K.σ.vertexOne ∧ z ≠ K.σ.vertexTwo) {x : ModelCoordinates}
    (hx : conj (SolidTorus.planeOf x) ∈ O) : IsLocalDiffeomorphAt (𝓡 3) PlaneCircleModel ∞ K.liftM x := by
  have hm' : SolidTorus.planeOf (ClosedTriangleGeometryFlatLifts.reflectDiffeo K.c₀ x) ∈ O := by
    rw [ClosedTriangleGeometryFlatLifts.reflectDiffeo_apply, ClosedTriangleGeometryFlatLifts.planeOf_reflectMap]; exact hx
  have h1' := IsLocalDiffeomorphAt.comp (hf := (ClosedTriangleGeometryFlatLifts.reflectDiffeo K.c₀).isLocalDiffeomorph x)
    (hg := K.isLocalDiffeomorphAt_liftP hO hOU hph h1 h2 hv hm')
  exact IsLocalDiffeomorphAt.comp (hf := h1') (hg := Seifert.FilledPantsGeometryOverlap.conjPairDiffeo.isLocalDiffeomorph _)

end Smooth

end SphDatum





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
