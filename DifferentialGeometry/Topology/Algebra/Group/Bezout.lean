module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.PNat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

theorem zpow_pair_closure_eq_zpowers {G : Type*} [Group G] (u h : G) (p : ℕ+) (q a b : ℤ)
    (hu : u ^ (p : ℕ) = h) (hpb : (p : ℤ) * b - a * q = 1) :
    (u ^ (-q)) ^ (p : ℕ) = h ^ (-q) ∧ (u ^ (-q)) ^ a * h ^ b = u ∧
      Subgroup.closure ({u ^ (-q), h} : Set G) = Subgroup.zpowers u := by
  have huz : u ^ (p : ℤ) = h := by simpa only [zpow_natCast] using hu
  have hpower : (u ^ (-q)) ^ (p : ℕ) = h ^ (-q) := by
    rw [← zpow_natCast, ← huz, ← zpow_mul, ← zpow_mul]
    congr 1
    ring
  have hlongitude : (u ^ (-q)) ^ a * h ^ b = u := by
    rw [← huz, ← zpow_mul, ← zpow_mul, ← zpow_add]
    have he : (-q) * a + (p : ℤ) * b = 1 := by nlinarith [hpb]
    rw [he, zpow_one]
  refine ⟨hpower, hlongitude, le_antisymm ?_ ?_⟩
  · apply (Subgroup.closure_le (Subgroup.zpowers u)).mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Subgroup.mem_zpowers_iff.mpr ⟨-q, rfl⟩
    · have he : z = h := Set.mem_singleton_iff.mp hz
      subst z
      exact Subgroup.mem_zpowers_iff.mpr ⟨p, huz⟩
  · apply Subgroup.zpowers_le.mpr
    let K := Subgroup.closure ({u ^ (-q), h} : Set G)
    have hc : u ^ (-q) ∈ K := Subgroup.subset_closure (Or.inl rfl)
    have hh : h ∈ K := Subgroup.subset_closure (Or.inr rfl)
    have hmem := K.mul_mem (K.zpow_mem hc a) (K.zpow_mem hh b)
    simpa only [hlongitude] using hmem

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Algebra.Group

theorem neg_mul_modEq_one_of_mul_sub_mul_eq_one (p q a b : ℤ) (h : p * b - a * q = 1) :
    Int.ModEq p ((-a) * q) 1 := by
  apply Int.modEq_of_dvd
  exact ⟨b, by linear_combination -h⟩

theorem odd_of_two_mul_sub_mul_eq_one (q a b : ℤ) (h : 2 * b - a * q = 1) : Odd q ∧ Odd a := by
  have hp : Odd (a * q) := by
    refine odd_iff_exists_bit1.mpr ⟨b - 1, ?_⟩
    linarith
  exact ⟨(Int.odd_mul.mp hp).2, (Int.odd_mul.mp hp).1⟩

end DifferentialGeometry.Topology.Algebra.Group
