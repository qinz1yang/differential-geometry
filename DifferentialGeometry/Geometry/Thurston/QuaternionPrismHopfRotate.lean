module

public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismAxisSign
public import DifferentialGeometry.Geometry.Thurston.QuaternionProjectiveHopf

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismAxisSign
open DifferentialGeometry.Geometry.QuaternionProjective

namespace DifferentialGeometry.Geometry.QuaternionPrismHopfRotate

local notation "QH" => Quaternion ℝ
local notation "UQ" => unitary (Quaternion ℝ)

def halfRoot : ℝ := Real.sqrt (1 / 2)

theorem halfRoot_sq : halfRoot ^ 2 = 1 / 2 := by
  rw [halfRoot, Real.sq_sqrt (by norm_num)]

def rotateValue : QH := ⟨halfRoot, 0, -halfRoot, 0⟩

def rotateUnit : UQ :=
  ⟨rotateValue, by
    rw [Unitary.mem_iff]
    have hnormSq : Quaternion.normSq rotateValue = 1 := by
      rw [Quaternion.normSq_def']
      simp [rotateValue, halfRoot_sq]
      norm_num
    exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
      by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩

theorem rotate_axis :
    star (rotateUnit : QH) * quaternionEightHopfAxis *
      (rotateUnit : QH) = axisI := by
  apply Quaternion.ext <;>
    simp [rotateUnit, rotateValue, quaternionEightHopfAxis,
      axisI]
  nlinarith [halfRoot_sq]

end DifferentialGeometry.Geometry.QuaternionPrismHopfRotate
