module

public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismFaithful

@[expose] public section

set_option autoImplicit false

noncomputable section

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
