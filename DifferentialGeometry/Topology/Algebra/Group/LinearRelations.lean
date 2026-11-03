module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology.Algebra.Group

open Finset

theorem zpow_euler_eq_one_of_linear_relations {G : Type*} [CommGroup G]
    {n : ℕ} (x : Fin n → G) (z : G) (p : Fin n → ℕ) (q : Fin n → ℤ) (c : ℤ)
    (hboundary : (∏ i, x i) * z ^ c = 1)
    (hfill : ∀ i, x i ^ p i * z ^ q i = 1) :
    z ^ (c * (∏ i, (p i : ℤ)) - ∑ i, q i * (∏ j ∈ univ.erase i, (p j : ℤ))) = 1 := by
  let X : Fin n → Additive G := fun i => Additive.ofMul (x i)
  let Z : Additive G := Additive.ofMul z
  let P : ℤ := ∏ i, (p i : ℤ)
  let Q : ℤ := ∑ i, q i * (∏ j ∈ univ.erase i, (p j : ℤ))
  let E : ℤ := c * P - Q
  have hb : (∑ i, X i) + c • Z = 0 := by
    simpa [X, Z, P] using congrArg Additive.ofMul hboundary
  have hf : ∀ i, (p i : ℤ) • X i + q i • Z = 0 := by
    intro i
    simpa [X, Z] using congrArg Additive.ofMul (hfill i)
  have hident :
      (∑ i, (∏ j ∈ univ.erase i, (p j : ℤ)) •
        ((p i : ℤ) • X i + q i • Z)) = P • (∑ i, X i) + Q • Z := by
    calc
      (∑ i, (∏ j ∈ univ.erase i, (p j : ℤ)) •
          ((p i : ℤ) • X i + q i • Z)) =
          ∑ i, (P • X i + (q i * ∏ j ∈ univ.erase i, (p j : ℤ)) • Z) := by
        apply sum_congr rfl
        intro i hi
        rw [smul_add, smul_smul, smul_smul]
        congr 1
        · rw [prod_erase_mul univ (fun j => (p j : ℤ)) (mem_univ i)]
        · rw [mul_comm]
      _ = P • (∑ i, X i) + Q • Z := by
        simp [Q, smul_sum, sum_add_distrib, sum_smul]
  have hsum : (∑ i, (∏ j ∈ univ.erase i, (p j : ℤ)) •
      ((p i : ℤ) • X i + q i • Z)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [hf, smul_zero]
  have hcomb : P • (∑ i, X i) + Q • Z = 0 := by
    rw [← hident]
    exact hsum
  have hb' : (∑ i, X i) = -(c • Z) := eq_neg_of_add_eq_zero_left hb
  rw [hb', smul_neg, smul_smul] at hcomb
  have hzero : (Q - c * P) • Z = 0 := by
    have hBA : Q • Z = (c * P) • Z := by
      have := eq_neg_of_add_eq_zero_left hcomb
      simpa [mul_comm] using this.symm
    rw [sub_smul, hBA, sub_self]
  have hE : E • Z = 0 := by
    have hneg : E = -(Q - c * P) := by
      dsimp [E]
      ring
    rw [hneg, neg_smul, hzero, neg_zero]
  simpa [Z, E, P, Q] using congrArg Additive.toMul hE

theorem finite_commutative_group_of_linear_relations {G : Type*} [CommGroup G]
    {n : ℕ} (x : Fin n → G) (z : G) (p : Fin n → ℕ) (q : Fin n → ℤ) (c : ℤ)
    (hp : ∀ i, 0 < p i) (hgen : Subgroup.closure (Set.range x ∪ {z}) = ⊤)
    (hboundary : (∏ i, x i) * z ^ c = 1)
    (hfill : ∀ i, x i ^ p i * z ^ q i = 1)
    (heuler : c * (∏ i, (p i : ℤ)) - ∑ i, q i * (∏ j ∈ univ.erase i, (p j : ℤ)) ≠ 0) :
    Finite G := by
  have hzpow := zpow_euler_eq_one_of_linear_relations x z p q c hboundary hfill
  have hz : IsOfFinOrder z :=
    isOfFinOrder_iff_zpow_eq_one.mpr
      ⟨_, heuler, by simpa only [mul_one] using hzpow⟩
  have hx : ∀ i, IsOfFinOrder (x i) := by
    intro i
    obtain ⟨m, hm, hzm⟩ := hz.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨p i * m, Nat.mul_pos (hp i) hm, ?_⟩
    have hzq : (z ^ q i) ^ m = 1 := by
      calc
        (z ^ q i) ^ m = (z ^ q i) ^ (m : ℤ) := (zpow_natCast (z ^ q i) m).symm
        _ = (z ^ (m : ℤ)) ^ q i := zpow_comm z (q i) m
        _ = 1 := by rw [zpow_natCast, hzm, one_zpow]
    have h := congrArg (fun a : G => a ^ m) (hfill i)
    simpa only [mul_pow, hzq, mul_one, ← pow_mul, one_pow] using h
  have htorsion : IsMulTorsion G := by
    have hle : Subgroup.closure (Set.range x ∪ {z}) ≤ CommGroup.torsion G := by
      apply (Subgroup.closure_le (CommGroup.torsion G)).mpr
      intro g hg
      rcases hg with hg | hg
      · obtain ⟨i, rfl⟩ := hg
        exact hx i
      · obtain rfl := hg
        exact hz
    rw [hgen] at hle
    exact CommGroup.torsion_eq_top_iff.mp (top_le_iff.mp hle)
  let : Group.FG G := Group.fg_iff.mpr
    ⟨Set.range x ∪ {z}, hgen, (Set.finite_range x).union (Set.finite_singleton z)⟩
  exact CommGroup.finite_of_fg_isMulTorsion G htorsion

end DifferentialGeometry.Topology.Algebra.Group
