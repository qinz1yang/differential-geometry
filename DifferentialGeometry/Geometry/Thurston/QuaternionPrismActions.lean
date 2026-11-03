module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionSphereActions
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Quaternion
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Real

namespace DifferentialGeometry.Geometry.QuaternionPrism

local notation "QH" => Quaternion ℝ
local notation "UQ" => unitary (Quaternion ℝ)

def rootComplex (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (n : ℝ))

private theorem coeComplex_pow_X127 (z : ℂ) (k : ℕ) :
    (z : QH) ^ k = ((z ^ k : ℂ) : QH) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_succ, ih, Quaternion.coeComplex_mul]

theorem rootComplex_primitive (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (rootComplex n) (2 * n) := by
  have hzero : 2 * n ≠ 0 := Nat.mul_ne_zero (by norm_num) (NeZero.ne n)
  have h := Complex.isPrimitiveRoot_exp (2 * n) hzero
  have harg :
      (Real.pi * Complex.I : ℂ) / (n : ℝ) =
        (2 * Real.pi * Complex.I : ℂ) / (2 * n : ℕ) := by
    push_cast
    field_simp [NeZero.ne n]
  change IsPrimitiveRoot (Complex.exp ((Real.pi * Complex.I : ℂ) / (n : ℝ))) (2 * n)
  rw [harg]
  exact h

theorem rootComplex_norm (n : ℕ) [NeZero n] :
    ‖rootComplex n‖ = 1 := by
  rw [rootComplex]
  have harg : (Real.pi * Complex.I : ℂ) / (n : ℝ) =
      ((Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
    field_simp [hn]
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I (Real.pi / (n : ℝ))

theorem rootComplex_pow_n (n : ℕ) [NeZero n] :
    rootComplex n ^ n = -1 := by
  rw [rootComplex, ← Complex.exp_nat_mul]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have harg : (n : ℂ) * ((Real.pi * Complex.I : ℂ) / (n : ℝ)) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast
    field_simp [hn]
  rw [harg, Complex.exp_pi_mul_I]

def rootUnit (n : ℕ) [NeZero n] : ℂˣ :=
  Units.mk0 (rootComplex n) (by
    intro h
    have hn := congrArg norm h
    rw [rootComplex_norm, norm_zero] at hn
    norm_num at hn)

theorem rootUnit_primitive (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (rootUnit n) (2 * n) := by
  have hplain : IsPrimitiveRoot ((rootUnit n : ℂˣ) : ℂ) (2 * n) := by
    simpa [rootUnit] using rootComplex_primitive n
  exact (IsPrimitiveRoot.coe_units_iff (ζ := rootUnit n)).mp hplain

noncomputable def characterSubgroup (n : ℕ) [NeZero n]
    (i : ZMod (2 * n)) : Subgroup.zpowers (rootUnit n) :=
  ((rootUnit_primitive n).zmodEquivZPowers i).toMul

def characterComplex (n : ℕ) [NeZero n] (i : ZMod (2 * n)) : ℂˣ :=
  characterSubgroup n i

theorem characterComplex_add (n : ℕ) [NeZero n] (i k : ZMod (2 * n)) :
    characterComplex n (i + k) =
      characterComplex n i * characterComplex n k := by
  simp [characterComplex, characterSubgroup]

theorem characterComplex_neg (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    characterComplex n (-i) = (characterComplex n i)⁻¹ := by
  simp [characterComplex, characterSubgroup]

theorem characterComplex_zero (n : ℕ) [NeZero n] :
    characterComplex n 0 = 1 := by
  simp [characterComplex, characterSubgroup]

theorem characterComplex_natCast (n : ℕ) [NeZero n] (k : ℕ) :
    characterComplex n (k : ZMod (2 * n)) = (rootUnit n) ^ k := by
  simp [characterComplex, characterSubgroup,
    IsPrimitiveRoot.zmodEquivZPowers_apply_coe_nat]

private theorem characterComplex_mem_roots_X127 (n : ℕ) [NeZero n]
    (i : ZMod (2 * n)) : characterComplex n i ∈ rootsOfUnity (2 * n) ℂ := by
  rw [← (rootUnit_primitive n).zpowers_eq]
  exact (characterSubgroup n i).property

theorem characterComplex_norm (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    ‖((characterComplex n i : ℂˣ) : ℂ)‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity (characterComplex_mem_roots_X127 n i)

def characterQ (n : ℕ) [NeZero n] (i : ZMod (2 * n)) : UQ :=
  ⟨((characterComplex n i : ℂˣ) : QH), by
    rw [Unitary.mem_iff]
    have hnormSq :
        Quaternion.normSq ((characterComplex n i : ℂˣ) : QH) = 1 := by
      calc
        Quaternion.normSq ((characterComplex n i : ℂˣ) : QH) =
            Complex.normSq ((characterComplex n i : ℂˣ) : ℂ) := by
          rw [Quaternion.normSq_def']
          simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
            Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
          rw [Complex.normSq_apply]
          ring
        _ = ‖((characterComplex n i : ℂˣ) : ℂ)‖ ^ 2 :=
          Complex.normSq_eq_norm_sq _
        _ = 1 := by rw [characterComplex_norm]; norm_num
    exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
      by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩

theorem characterQ_add (n : ℕ) [NeZero n] (i k : ZMod (2 * n)) :
    characterQ n (i + k) = characterQ n i * characterQ n k := by
  apply Subtype.ext
  simp [characterQ, characterComplex_add, Quaternion.coeComplex_mul]

theorem characterQ_zero (n : ℕ) [NeZero n] :
    characterQ n 0 = 1 := by
  apply Subtype.ext
  simp [characterQ, characterComplex_zero]

theorem characterQ_natCast (n : ℕ) [NeZero n] (k : ℕ) :
    characterQ n (k : ZMod (2 * n)) =
      (⟨(rootComplex n : QH), by
        rw [Unitary.mem_iff]
        have hnormSq : Quaternion.normSq (rootComplex n : QH) = 1 := by
          calc
            Quaternion.normSq (rootComplex n : QH) =
                Complex.normSq (rootComplex n) := by
              rw [Quaternion.normSq_def']
              simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
                Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
              rw [Complex.normSq_apply]
              ring
            _ = ‖rootComplex n‖ ^ 2 := Complex.normSq_eq_norm_sq _
            _ = 1 := by rw [rootComplex_norm]; norm_num
        exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
          by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩ : UQ) ^ k := by
  apply Subtype.ext
  change ((characterComplex n (k : ZMod (2 * n)) : ℂˣ) : QH) =
      ((rootComplex n : QH) ^ k)
  rw [characterComplex_natCast]
  change Quaternion.ofComplex (rootComplex n ^ k) =
    (Quaternion.ofComplex (rootComplex n) : QH) ^ k
  exact (Quaternion.ofComplex).map_pow _ _

def alpha (n : ℕ) [NeZero n] : UQ := characterQ n 1

theorem alpha_pow_n (n : ℕ) [NeZero n] :
    ((alpha n ^ n : UQ) : QH) = -1 := by
  have hroot : alpha n =
      (⟨(rootComplex n : QH), by
        rw [Unitary.mem_iff]
        have hnormSq : Quaternion.normSq (rootComplex n : QH) = 1 := by
          calc
            Quaternion.normSq (rootComplex n : QH) =
                Complex.normSq (rootComplex n) := by
              rw [Quaternion.normSq_def']
              simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
                Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
              rw [Complex.normSq_apply]
              ring
            _ = ‖rootComplex n‖ ^ 2 := Complex.normSq_eq_norm_sq _
            _ = 1 := by rw [rootComplex_norm]; norm_num
        exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
          by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩ : UQ) := by
    simpa [alpha] using characterQ_natCast n 1
  rw [hroot]
  simp only [SubmonoidClass.coe_pow]
  change (rootComplex n : QH) ^ n = (-1 : QH)
  have hpow : (rootComplex n : QH) ^ n =
      ((rootComplex n ^ n : ℂ) : QH) := by
    exact coeComplex_pow_X127 (rootComplex n) n
  have hlast : ((rootComplex n ^ n : ℂ) : QH) = (-1 : QH) := by
    rw [rootComplex_pow_n]
    simpa using Quaternion.coeComplex_coe (-1 : ℝ)
  exact hpow.trans hlast

def jValue_X127 : QH := ⟨0, 0, 1, 0⟩

def jUnit : UQ :=
  ⟨jValue_X127, by
    rw [Unitary.mem_iff]
    have hnormSq : Quaternion.normSq jValue_X127 = 1 := by
      rw [Quaternion.normSq_def']
      norm_num [jValue_X127]
    exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
      by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩

theorem jUnit_sq (n : ℕ) [NeZero n] :
    jUnit * jUnit = alpha n ^ n := by
  apply Subtype.ext
  calc
    jValue_X127 * jValue_X127 = -1 := by
      apply Quaternion.ext <;> norm_num [jValue_X127]
    _ = ((alpha n ^ n : UQ) : QH) := (alpha_pow_n n).symm

theorem alpha_pow_eq_character_n (n : ℕ) [NeZero n] :
    alpha n ^ n = characterQ n (n : ZMod (2 * n)) := by
  calc
    alpha n ^ n =
        (⟨(rootComplex n : QH), by
          rw [Unitary.mem_iff]
          have hnormSq : Quaternion.normSq (rootComplex n : QH) = 1 := by
            calc
              Quaternion.normSq (rootComplex n : QH) =
                  Complex.normSq (rootComplex n) := by
                rw [Quaternion.normSq_def']
                simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
                  Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
                rw [Complex.normSq_apply]
                ring
              _ = ‖rootComplex n‖ ^ 2 := Complex.normSq_eq_norm_sq _
              _ = 1 := by rw [rootComplex_norm]; norm_num
          exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
            by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩ : UQ) ^ n := by
      have hroot : alpha n =
          (⟨(rootComplex n : QH), by
            rw [Unitary.mem_iff]
            have hnormSq : Quaternion.normSq (rootComplex n : QH) = 1 := by
              calc
                Quaternion.normSq (rootComplex n : QH) =
                    Complex.normSq (rootComplex n) := by
                  rw [Quaternion.normSq_def']
                  simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex,
                    Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
                  rw [Complex.normSq_apply]
                  ring
                _ = ‖rootComplex n‖ ^ 2 := Complex.normSq_eq_norm_sq _
                _ = 1 := by rw [rootComplex_norm]; norm_num
            exact ⟨by rw [Quaternion.star_mul_self, hnormSq]; rfl,
              by rw [Quaternion.self_mul_star, hnormSq]; rfl⟩⟩ : UQ) := by
        simpa [alpha] using characterQ_natCast n 1
      rw [hroot]
    _ = characterQ n (n : ZMod (2 * n)) := by
      symm
      simpa using characterQ_natCast n n

private theorem j_conj_complex_X127 (z : ℂ) :
    jValue_X127 * (z : QH) * star jValue_X127 = (star z : QH) := by
  apply Quaternion.ext <;> simp [jValue_X127, Quaternion.coeComplex]

theorem j_conj_character (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    jUnit * characterQ n i * jUnit⁻¹ =
      characterQ n (-i) := by
  apply Subtype.ext
  change jValue_X127 * ((characterComplex n i : ℂˣ) : QH) *
      star jValue_X127 = ((characterComplex n (-i) : ℂˣ) : QH)
  rw [j_conj_complex_X127, characterComplex_neg]
  have hnormSq : Complex.normSq ((characterComplex n i : ℂˣ) : ℂ) = 1 := by
    calc
      Complex.normSq ((characterComplex n i : ℂˣ) : ℂ) =
          ‖((characterComplex n i : ℂˣ) : ℂ)‖ ^ 2 :=
        Complex.normSq_eq_norm_sq _
      _ = 1 := by rw [characterComplex_norm]; norm_num
  apply Quaternion.ext <;> simp [Quaternion.coeComplex, hnormSq]

theorem characterQ_mul_j (n : ℕ) [NeZero n] (i : ZMod (2 * n)) :
    characterQ n i * jUnit =
      jUnit * characterQ n (-i) := by
  have h := j_conj_character n (-i)
  have hneg : -(-i) = i := by abel
  rw [hneg] at h
  calc
    characterQ n i * jUnit =
        (jUnit * characterQ n (-i) * jUnit⁻¹) * jUnit := by
      rw [h]
    _ = jUnit * characterQ n (-i) := by group

def value (n : ℕ) [NeZero n] : QuaternionGroup n → UQ
  | .a i => characterQ n i
  | .xa i => jUnit * characterQ n i

def hom (n : ℕ) [NeZero n] : QuaternionGroup n →* UQ where
  toFun := value n
  map_one' := by
    rw [QuaternionGroup.one_def]
    exact characterQ_zero n
  map_mul' q r := by
    rcases q with i | i <;> rcases r with k | k
    · simpa [value, QuaternionGroup.a_mul_a] using characterQ_add n i k
    · rw [QuaternionGroup.a_mul_xa, value]
      symm
      calc
        characterQ n i * (jUnit * characterQ n k) =
            (characterQ n i * jUnit) * characterQ n k := by
          rw [mul_assoc]
        _ = (jUnit * characterQ n (-i)) * characterQ n k := by
          rw [characterQ_mul_j]
        _ = jUnit * characterQ n (k - i) := by
          rw [mul_assoc, ← characterQ_add]
          congr 2
          abel
    · rw [QuaternionGroup.xa_mul_a, value]
      symm
      calc
        (jUnit * characterQ n i) * characterQ n k =
            jUnit * (characterQ n i * characterQ n k) := by
          rw [← mul_assoc]
        _ = jUnit * characterQ n (i + k) := by
          rw [characterQ_add]
    · rw [QuaternionGroup.xa_mul_xa, value]
      symm
      calc
        (jUnit * characterQ n i) *
            (jUnit * characterQ n k) =
          (jUnit * jUnit) *
            (characterQ n (-i) * characterQ n k) := by
          calc
            (jUnit * characterQ n i) *
                (jUnit * characterQ n k) =
              ((jUnit * characterQ n i) * jUnit) *
                characterQ n k := by group
            _ = (jUnit *
                (characterQ n i * jUnit)) *
                characterQ n k := by rw [← mul_assoc]
            _ = (jUnit *
                (jUnit * characterQ n (-i))) *
                characterQ n k := by rw [characterQ_mul_j]
            _ = (jUnit * jUnit) *
                (characterQ n (-i) * characterQ n k) := by group
        _ = characterQ n (n : ZMod (2 * n)) *
            (characterQ n (-i) * characterQ n k) := by
          rw [jUnit_sq n, alpha_pow_eq_character_n n]
        _ = characterQ n (n + ((-i) + k)) := by
          rw [← characterQ_add, ← characterQ_add]
        _ = characterQ n (n + k - i) := by congr 2; abel

instance instHomRangeFinite_X127 (n : ℕ) [NeZero n] :
    Finite (hom n).range :=
  Finite.of_surjective (hom n).rangeRestrict (hom n).rangeRestrict_surjective

def spaceForm (n : ℕ) [NeZero n] : SphericalSpaceFormGroup :=
  quaternionLeftSpaceForm (hom n).range

end DifferentialGeometry.Geometry.QuaternionPrism
