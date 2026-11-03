module

public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismActions

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.QuaternionPrism

namespace DifferentialGeometry.Geometry.QuaternionPrismAxisSign

local notation "QH" => Quaternion ℝ
local notation "UQ" => unitary (Quaternion ℝ)

def axisI : QH := ⟨0, 1, 0, 0⟩

theorem j_flips_axisI :
    star (jUnit : QH) * axisI * (jUnit : QH) = -axisI := by
  have hjval : (jUnit : QH) = (⟨0, 0, 1, 0⟩ : QH) := rfl
  rw [hjval]
  apply Quaternion.ext <;> norm_num [axisI]

private theorem character_fixes_axisI_X127 (n : ℕ) [NeZero n]
    (i : ZMod (2 * n)) :
    star (characterQ n i : QH) * axisI *
        (characterQ n i : QH) = axisI := by
  let a : UQ := characterQ n i
  have hunit : star (a : QH) * (a : QH) = 1 := a.property.1
  have hcomm : (a : QH) * axisI = axisI * (a : QH) := by
    apply Quaternion.ext <;>
      simp [a, axisI, characterQ, Quaternion.coeComplex]
  have hstarcomm : star (a : QH) * axisI =
      axisI * star (a : QH) := by
    apply Quaternion.ext <;>
      simp [a, axisI, characterQ, Quaternion.coeComplex]
  calc
    star (a : QH) * axisI * (a : QH) =
        (axisI * star (a : QH)) * (a : QH) := by rw [hstarcomm]
    _ = axisI * (star (a : QH) * (a : QH)) := by rw [mul_assoc]
    _ = axisI := by rw [hunit, mul_one]

theorem value_normalizes_axisI (n : ℕ) [NeZero n]
    (q : QuaternionGroup n) :
    star (value n q : QH) * axisI * (value n q : QH) =
        axisI ∨
      star (value n q : QH) * axisI * (value n q : QH) =
        -axisI := by
  cases q with
  | a i => exact Or.inl (character_fixes_axisI_X127 n i)
  | xa i =>
      right
      change star ((jUnit : QH) * (characterQ n i : QH)) *
        axisI * ((jUnit : QH) * (characterQ n i : QH)) =
          -axisI
      rw [star_mul]
      have hj := j_flips_axisI
      have ha := character_fixes_axisI_X127 n i
      calc
        (star (characterQ n i : QH) * star (jUnit : QH)) *
            axisI * ((jUnit : QH) * (characterQ n i : QH)) =
          (star (characterQ n i : QH) *
            (star (jUnit : QH) * axisI * (jUnit : QH))) *
              (characterQ n i : QH) := by noncomm_ring
        _ = (star (characterQ n i : QH) * (-axisI)) *
              (characterQ n i : QH) := by rw [hj]
        _ = -axisI := by
          calc
            (star (characterQ n i : QH) * (-axisI)) *
                (characterQ n i : QH) =
              -(star (characterQ n i : QH) * axisI *
                (characterQ n i : QH)) := by noncomm_ring
            _ = -axisI := by rw [ha]

end DifferentialGeometry.Geometry.QuaternionPrismAxisSign
