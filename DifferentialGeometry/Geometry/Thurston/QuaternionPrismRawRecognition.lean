module

public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismActions
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismCircleBundleRaw
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismConjugateRaw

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

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismFaithful

namespace DifferentialGeometry.Geometry.QuaternionPrismSpaceFormFaithful

local notation "UQ" => unitary (Quaternion ℝ)

def prismSpaceFormGroupEquiv (n : ℕ) [NeZero n] :
    QuaternionGroup n ≃* (spaceForm n).group :=
  (MonoidHom.ofInjective (hom_injective n)).trans
    (quaternionLeftSpaceFormEquiv ((hom n).range))

theorem prismSpaceFormGroup_card (n : ℕ) [NeZero n] :
    Nat.card (spaceForm n).group = 4 * n := by
  rw [← Nat.card_congr (prismSpaceFormGroupEquiv n).toEquiv,
    Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem prismSpaceForm_noncommutative (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∃ a b : (spaceForm n).group, a * b ≠ b * a := by
  refine ⟨prismSpaceFormGroupEquiv n (.a 1),
    prismSpaceFormGroupEquiv n (.xa 0), ?_⟩
  intro h
  have hne : (QuaternionGroup.a 1 : QuaternionGroup n) * .xa 0 ≠
      .xa 0 * .a 1 := by
    rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
    intro hz
    have hindex := congrArg (fun q : QuaternionGroup n =>
      match q with
      | .a i => i
      | .xa i => i) hz
    have htwo : (2 : ZMod (2 * n)) = 0 := by
      have ht := congrArg (fun z : ZMod (2 * n) => z + 1) hindex
      norm_num at ht
      exact ht.symm
    have hdiv : 2 * n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * n)).mp htwo
    have hbound : 2 ≤ 2 * n := by omega
    have := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have he := (prismSpaceFormGroupEquiv n).injective
    ((prismSpaceFormGroupEquiv n).map_mul _ _ |>.trans
      (h.trans ((prismSpaceFormGroupEquiv n).map_mul _ _).symm))
  exact hne he

end DifferentialGeometry.Geometry.QuaternionPrismSpaceFormFaithful

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

namespace DifferentialGeometry.Geometry.QuaternionPrismRawRecognition

open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismCircleBundleRaw
open DifferentialGeometry.Geometry.QuaternionPrismSpaceFormFaithful

theorem noncyclic_prismRaw (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Nat.card (spaceForm n).group = 4 * n ∧
      (∃ a b : (spaceForm n).group, a * b ≠ b * a) ∧
      Nonempty (RawGraphPresentation (NoCuts.carrier
        ((spaceForm n).manifold.ulift.{0, u}))) := by
  exact ⟨prismSpaceFormGroup_card n,
    prismSpaceForm_noncommutative n hn,
    prismHopfRawPresentation_ulift n⟩

end DifferentialGeometry.Geometry.QuaternionPrismRawRecognition

namespace DifferentialGeometry.Geometry.QuaternionPrismHopfPresentation

open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismCircleBundleRaw
open DifferentialGeometry.Geometry.QuaternionPrismConjugateRaw
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped _root_.Manifold

theorem prismRaw_one_component (n : ℕ) [NeZero n] :
    (prismHopfRawPresentation n).components.count = 1 :=
  RawGraphPresentation.ofClosedCircleFibration_components_count
    (spaceForm n).manifold (QuaternionSpaceForm.prismHopfCircleFibration n)

theorem prismRaw_no_pairing (n : ℕ) [NeZero n] :
    (prismHopfRawPresentation n).pairing.count = 0 :=
  RawGraphPresentation.ofClosedCircleFibration_pairing_count
    (spaceForm n).manifold (QuaternionSpaceForm.prismHopfCircleFibration n)

theorem prismProjectedHopf_proper_submersion (n : ℕ) [NeZero n]
    (x : (spaceForm n).Orbit) :
    IsProperMap (QuaternionSpaceForm.prismProjectedHopf n) ∧
      Function.Surjective (mfderiv (𝓡 3) (𝓡 2) (QuaternionSpaceForm.prismProjectedHopf n) x) :=
  ⟨QuaternionSpaceForm.prismProjectedHopf_isProper n, QuaternionSpaceForm.prismProjectedHopf_mfderiv_surjective n x⟩

theorem prismRaw_identity_conjugate (n : ℕ) [NeZero n] :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (conjSphericalSpaceFormGroup (spaceForm n)
        (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))).manifold.ulift.{0, u})) :=
  nonempty_rawGraphPresentation_conjugatePrism n _

end DifferentialGeometry.Geometry.QuaternionPrismHopfPresentation
