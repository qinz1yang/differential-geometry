module

public import DifferentialGeometry.Topology.Manifold.Quotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

def holonomyPow (σ : ℤˣ) (k : ℤ) : ℝ := (((σ ^ k : ℤˣ) : ℤ) : ℝ)

theorem holonomyPow_zero (σ : ℤˣ) : holonomyPow σ 0 = 1 := by
  simp [holonomyPow]

theorem holonomyPow_add (σ : ℤˣ) (a b : ℤ) :
    holonomyPow σ (a + b) = holonomyPow σ a * holonomyPow σ b := by
  simp [holonomyPow, zpow_add]

theorem abs_holonomyPow (σ : ℤˣ) (k : ℤ) : |holonomyPow σ k| = 1 := by
  unfold holonomyPow
  rcases Int.units_eq_one_or (σ ^ k) with h | h <;> rw [h] <;> simp

def NormalCover : ℤˣ → Type := fun _ => ℝ × ℝ

namespace NormalCover

variable (σ : ℤˣ)

def mk (t h : ℝ) : NormalCover σ := (t, h)

def time (z : NormalCover σ) : ℝ := (show ℝ × ℝ from z).1

def fiber (z : NormalCover σ) : ℝ := (show ℝ × ℝ from z).2

instance : SMul (Multiplicative ℤ) (NormalCover σ) where
  smul n z := mk σ (time σ z + ((Multiplicative.toAdd n : ℤ) : ℝ))
    (holonomyPow σ (Multiplicative.toAdd n) * fiber σ z)

theorem smul_def (n : Multiplicative ℤ) (z : NormalCover σ) :
    n • z = mk σ (time σ z + ((Multiplicative.toAdd n : ℤ) : ℝ))
      (holonomyPow σ (Multiplicative.toAdd n) * fiber σ z) := rfl

@[simp] theorem time_mk (t h : ℝ) : time σ (mk σ t h) = t := rfl

@[simp] theorem fiber_mk (t h : ℝ) : fiber σ (mk σ t h) = h := rfl

theorem mk_time_fiber (z : NormalCover σ) : mk σ (time σ z) (fiber σ z) = z := rfl

instance : MulAction (Multiplicative ℤ) (NormalCover σ) where
  one_smul z := by
    rw [smul_def, toAdd_one, Int.cast_zero, add_zero, holonomyPow_zero, one_mul, mk_time_fiber]
  mul_smul a b z := by
    rw [smul_def, smul_def, smul_def, time_mk, fiber_mk, toAdd_mul, holonomyPow_add, Int.cast_add]
    congr 1
    · ring
    · ring

end NormalCover

abbrev NormalLineBundle (σ : ℤˣ) : Type :=
  MulAction.orbitRel.Quotient (Multiplicative ℤ) (NormalCover σ)

namespace NormalLineBundle

variable (σ : ℤˣ)

def proj : NormalCover σ → NormalLineBundle σ := Quotient.mk _

def mk (t h : ℝ) : NormalLineBundle σ := proj σ (NormalCover.mk σ t h)

def fiberAbs : NormalLineBundle σ → ℝ :=
  Quotient.lift (fun z : NormalCover σ => |NormalCover.fiber σ z|) (by
    intro a b hab
    obtain ⟨n, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
    change |NormalCover.fiber σ (n • b)| = |NormalCover.fiber σ b|
    rw [NormalCover.smul_def, NormalCover.fiber_mk, abs_mul, abs_holonomyPow, one_mul])

end NormalLineBundle

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
