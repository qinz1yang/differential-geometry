module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometryData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSpec
public import DifferentialGeometry.Topology.Algebra.Group.TriangleArithmetic
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Int
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Int
import all Mathlib.Algebra.Order.Ring.Rat
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Algebra.Star.Rat
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Algebra.Order.Star.Int
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Rat.Cast.Defs
import all Mathlib.Algebra.Order.Star.Rat
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.LinearCombination.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

open DifferentialGeometry.Topology.Algebra.Group

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

namespace Data.SeifertData

variable (d : SeifertData)

theorem closedConnectionModel_of_sph (hχ : 0 < d.orbChi) :
    d.closedConnectionModel = .spherical := by
  simp [closedConnectionModel, hχ]

end Data.SeifertData

namespace BlockCharts.SeifertBlockCharts

variable {W : CompactCarrier.{u}} {d : Seifert.Data.SeifertData} (C : SeifertBlockCharts W d)
  (hc : d.ports = 0) (h3 : d.cones.length = 3)

theorem one_lt_sum_inv_holeOrder_of_sph (hχ : 0 < d.orbChi) :
    1 < (1 / (C.holeOrder hc h3 1 : ℝ) + 1 / C.holeOrder hc h3 2 + 1 / C.holeOrder hc h3 0) := by
  have h := C.orbChi_eq_holes hc h3
  rw [Fin.sum_univ_three] at h
  have hq : 1 < (1 / (C.holeOrder hc h3 1 : ℚ) + 1 / C.holeOrder hc h3 2 +
      1 / C.holeOrder hc h3 0) := by linarith
  have := (Rat.cast_lt (K := ℝ)).2 hq
  push_cast at this
  exact this

def closedSphShape (hχ : 0 < d.orbChi) : CompactShape where
  curv := .spherical
  p₁ := C.holeOrder hc h3 1
  p₂ := C.holeOrder hc h3 2
  p₃ := C.holeOrder hc h3 0
  two_le_p₁ := C.two_le_holeOrder hc h3 1
  two_le_p₂ := C.two_le_holeOrder hc h3 2
  two_le_p₃ := C.two_le_holeOrder hc h3 0
  angle_cond := Or.inr (Or.inr ⟨rfl, C.one_lt_sum_inv_holeOrder_of_sph hc h3 hχ⟩)

theorem closedSphShape_curv (hχ : 0 < d.orbChi) :
    (C.closedSphShape hc h3 hχ).curv = .spherical := rfl

end BlockCharts.SeifertBlockCharts





variable (d : Seifert.Data.SeifertData)

def sphStep : ℝ := Real.pi * (d.orbChi : ℝ) / (d.euler : ℝ)

variable {d}

theorem euler_ne_zero_of_sph (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi) :
    (d.euler : ℝ) ≠ 0 :=
  Rat.cast_ne_zero.2 (d.euler_ne_zero_of_three_cones hc h3 hχ)

theorem sphStep_mul_euler (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi) :
    sphStep d * d.euler = Real.pi * d.orbChi := by
  rw [sphStep, div_mul_cancel₀ _ (euler_ne_zero_of_sph hc h3 hχ)]

theorem sphStep_ne_zero (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi) :
    sphStep d ≠ 0 := by
  have hχ' : (0 : ℝ) < d.orbChi := Rat.cast_pos.2 hχ
  rw [sphStep]
  exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hχ'.ne') (euler_ne_zero_of_sph hc h3 hχ)

theorem exists_two_pi_eq_mul_sphStep {W : CompactCarrier.{u}} (C : BlockCharts.SeifertBlockCharts W d)
    (hc : d.ports = 0) (h3 : d.cones.length = 3) (hχ : 0 < d.orbChi) :
    ∃ n : ℤ, n ≠ 0 ∧ 2 * Real.pi = n * sphStep d := by
  set a : ℕ := C.holeOrder hc h3 0
  set b : ℕ := C.holeOrder hc h3 1
  set c : ℕ := C.holeOrder hc h3 2
  have ha := C.two_le_holeOrder hc h3 0
  have hb := C.two_le_holeOrder hc h3 1
  have hcc := C.two_le_holeOrder hc h3 2
  have hO := C.orbChi_eq_holes hc h3
  have hE := C.euler_eq_holes hc h3
  rw [Fin.sum_univ_three] at hO hE
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hcR : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hOR : (d.orbChi : ℝ) = 1 / a + 1 / b + 1 / c - 1 := by
    rw [hO]
    push_cast
    rfl
  have hER : (d.euler : ℝ) = -((C.holeTwist hc h3 0 : ℝ) / a + (C.holeTwist hc h3 1 : ℝ) / b +
      (C.holeTwist hc h3 2 : ℝ) / c) := by
    rw [hE]
    push_cast
    rfl
  have hχR : (0 : ℝ) < d.orbChi := Rat.cast_pos.2 hχ
  have hlt : (a : ℤ) * b * c < b * c + a * c + a * b := by
    rw [hOR] at hχR
    have h1 : (0 : ℝ) < (b * c + a * c + a * b - a * b * c) / (a * b * c) := by
      rw [show ((b : ℝ) * c + a * c + a * b - a * b * c) / (a * b * c) =
        1 / a + 1 / b + 1 / c - 1 by field_simp]
      exact hχR
    have h2 : (0 : ℝ) < b * c + a * c + a * b - a * b * c :=
      (div_pos_iff_of_pos_right (by positivity)).1 h1
    have h3 : ((a : ℤ) : ℝ) * b * c < b * c + a * c + a * b := by push_cast; linarith
    exact_mod_cast h3
  obtain ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := spherical_triple_dvd (by omega : (2 : ℤ) ≤ a)
    (by omega : (2 : ℤ) ≤ b) (by omega : (2 : ℤ) ≤ c) hlt
  set Dz : ℤ := b * c + a * c + a * b - a * b * c with hDz
  refine ⟨-(C.holeTwist hc h3 0 * k₀ + C.holeTwist hc h3 1 * k₁ + C.holeTwist hc h3 2 * k₂),
    ?_, ?_⟩
  · intro hn
    have he := euler_ne_zero_of_sph hc h3 hχ
    apply he
    rw [hER]
    have hD : (Dz : ℝ) ≠ 0 := by
      have : (0 : ℤ) < Dz := by rw [hDz]; linarith
      exact_mod_cast this.ne'
    have hk₀R : (2 : ℝ) * b * c = Dz * k₀ := by exact_mod_cast hk₀
    have hk₁R : (2 : ℝ) * a * c = Dz * k₁ := by exact_mod_cast hk₁
    have hk₂R : (2 : ℝ) * a * b = Dz * k₂ := by exact_mod_cast hk₂
    have hnR : ((C.holeTwist hc h3 0 : ℝ) * k₀ + (C.holeTwist hc h3 1 : ℝ) * k₁ +
        (C.holeTwist hc h3 2 : ℝ) * k₂) = 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hn
      push_cast at this
      linarith
    field_simp
    have e : (Dz : ℝ) * ((C.holeTwist hc h3 0 : ℝ) * k₀ + (C.holeTwist hc h3 1 : ℝ) * k₁ +
        (C.holeTwist hc h3 2 : ℝ) * k₂) = 2 * ((C.holeTwist hc h3 0 : ℝ) * b * c +
          (C.holeTwist hc h3 1 : ℝ) * a * c + (C.holeTwist hc h3 2 : ℝ) * a * b) := by
      linear_combination (C.holeTwist hc h3 0 : ℝ) * hk₀R.symm +
        (C.holeTwist hc h3 1 : ℝ) * hk₁R.symm + (C.holeTwist hc h3 2 : ℝ) * hk₂R.symm
    rw [hnR, mul_zero] at e
    linear_combination e / 2
  · have he := euler_ne_zero_of_sph hc h3 hχ
    have hk₀R : (2 : ℝ) * b * c = Dz * k₀ := by exact_mod_cast hk₀
    have hk₁R : (2 : ℝ) * a * c = Dz * k₁ := by exact_mod_cast hk₁
    have hk₂R : (2 : ℝ) * a * b = Dz * k₂ := by exact_mod_cast hk₂
    have hDR : (Dz : ℝ) = b * c + a * c + a * b - a * b * c := by rw [hDz]; push_cast; ring
    set q₀ : ℝ := (C.holeTwist hc h3 0 : ℝ)
    set q₁ : ℝ := (C.holeTwist hc h3 1 : ℝ)
    set q₂ : ℝ := (C.holeTwist hc h3 2 : ℝ)
    set S : ℝ := q₀ * k₀ + q₁ * k₁ + q₂ * k₂ with hS
    have hO'' : (d.orbChi : ℝ) * (a * b * c) = Dz := by
      rw [hOR, hDR]
      field_simp
    have hE'' : (d.euler : ℝ) * (a * b * c) = -(q₀ * b * c + q₁ * a * c + q₂ * a * b) := by
      rw [hER]
      field_simp
    have hkey : ((d.orbChi : ℝ) * S + 2 * d.euler) * (a * b * c) = 0 := by
      linear_combination S * hO'' + 2 * hE'' - (q₀ * hk₀R + q₁ * hk₁R + q₂ * hk₂R)
    have habc : (a : ℝ) * b * c ≠ 0 := by positivity
    have hkey' : (d.orbChi : ℝ) * S + 2 * d.euler = 0 :=
      (mul_eq_zero.1 hkey).resolve_right habc
    rw [sphStep, mul_div_assoc', eq_div_iff he]
    push_cast
    linear_combination Real.pi * hkey'





end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
