module

public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismActions

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.QuaternionPrism

namespace DifferentialGeometry.Geometry.QuaternionPrismFaithful

theorem characterComplex_injective (n : ℕ) [NeZero n] :
    Function.Injective (characterComplex n) := by
  intro i k h
  have hsub : characterSubgroup n i = characterSubgroup n k :=
    Subtype.ext h
  change Additive.toMul ((rootUnit_primitive n).zmodEquivZPowers i) =
    Additive.toMul ((rootUnit_primitive n).zmodEquivZPowers k) at hsub
  exact (rootUnit_primitive n).zmodEquivZPowers.injective
    (Additive.toMul.injective hsub)

theorem characterQ_injective (n : ℕ) [NeZero n] :
    Function.Injective (characterQ n) := by
  intro i k h
  have hv := congrArg Subtype.val h
  have hcomplex : characterComplex n i = characterComplex n k := by
    apply Units.ext
    apply Complex.ext
    · simpa [characterQ, Quaternion.re_coeComplex] using
        congrArg (fun z : Quaternion ℝ => z.re) hv
    · simpa [characterQ, Quaternion.imI_coeComplex] using
        congrArg (fun z : Quaternion ℝ => z.imI) hv
  exact characterComplex_injective n hcomplex

private theorem characterQ_ne_j_mul_character_X127 (n : ℕ) [NeZero n]
    (i k : ZMod (2 * n)) :
    characterQ n i ≠ jUnit * characterQ n k := by
  intro h
  have hjval : (jUnit : Quaternion ℝ) = (⟨0, 0, 1, 0⟩ : Quaternion ℝ) := rfl
  have hv := congrArg Subtype.val h
  change ((characterComplex n i : ℂˣ) : Quaternion ℝ) =
    (jUnit : Quaternion ℝ) *
      ((characterComplex n k : ℂˣ) : Quaternion ℝ) at hv
  rw [hjval] at hv
  have hre : (((characterComplex n i : ℂˣ) : ℂ).re) = 0 := by
    have hr := congrArg (fun z : Quaternion ℝ => z.re) hv
    simpa [Quaternion.coeComplex] using hr
  have him : (((characterComplex n i : ℂˣ) : ℂ).im) = 0 := by
    have hi := congrArg (fun z : Quaternion ℝ => z.imI) hv
    simpa [Quaternion.coeComplex] using hi
  have hzero : ((characterComplex n i : ℂˣ) : ℂ) = 0 := by
    apply Complex.ext
    · exact hre
    · exact him
  exact (Units.ne_zero (characterComplex n i)) hzero

theorem hom_injective (n : ℕ) [NeZero n] :
    Function.Injective (hom n) := by
  intro q r h
  change value n q = value n r at h
  cases q with
  | a i =>
      cases r with
      | a k =>
          exact congrArg QuaternionGroup.a
            (characterQ_injective n (by simpa [value] using h))
      | xa k =>
          exact (characterQ_ne_j_mul_character_X127 n i k
            (by simpa [value] using h)).elim
  | xa i =>
      cases r with
      | a k =>
          exact (characterQ_ne_j_mul_character_X127 n k i
            (by simpa [value] using h.symm)).elim
      | xa k =>
          have hchar : characterQ n i = characterQ n k :=
            by simpa [value] using h
          exact congrArg QuaternionGroup.xa (characterQ_injective n hchar)

end DifferentialGeometry.Geometry.QuaternionPrismFaithful
