module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace ENat

theorem tsum_lt_tsum_of_embedding
    {α β : Type*} [Finite α] [Finite β] (f : α → ℕ∞) (g : β → ℕ∞)
    (e : α ↪ β) (hf : ∀ a, f a ≠ ⊤) (hg : ∀ b, g b ≠ ⊤)
    (hle : ∀ a, f a ≤ g (e a))
    (hstrict : (∃ a, f a < g (e a)) ∨ ∃ b, b ∉ Set.range e ∧ 0 < g b) :
    ∑' a, f a < ∑' b, g b := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let F : α → ℕ := fun a => (f a).toNat
  let G : β → ℕ := fun b => (g b).toNat
  have hleNat : ∀ a, F a ≤ G (e a) := by
    intro a
    exact ENat.toNat_le_toNat (hle a) (hg (e a))
  have hsumImage : ∑ b ∈ Finset.univ.image e, G b = ∑ a, G (e a) := by
    exact Finset.sum_image e.injective.injOn
  have hNat : ∑ a, F a < ∑ b, G b := by
    rcases hstrict with ⟨a, ha⟩ | ⟨b, hb, hbpos⟩
    · have haNat : F a < G (e a) := by
        rw [← ENat.natCast_lt_natCast]
        rwa [ENat.natCast_toNat (hf a), ENat.natCast_toNat (hg (e a))]
      have hlt : ∑ a, F a < ∑ a, G (e a) :=
        Finset.sum_lt_sum (fun a _ => hleNat a)
          ⟨a, Finset.mem_univ a, haNat⟩
      apply hlt.trans_le
      rw [← hsumImage]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have hbnot : b ∉ Finset.univ.image e := by
        intro hmem
        obtain ⟨a, -, hab⟩ := Finset.mem_image.mp hmem
        exact hb ⟨a, hab⟩
      have hbposNat : 0 < G b := by
        apply ENat.natCast_lt_natCast.mp
        rw [Nat.cast_zero, ENat.natCast_toNat (hg b)]
        exact hbpos
      have hleSum : ∑ a, F a ≤ ∑ a, G (e a) :=
        Finset.sum_le_sum fun a _ => hleNat a
      apply hleSum.trans_lt
      rw [← hsumImage]
      exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _)
        (Finset.mem_univ b) hbnot hbposNat (fun _ _ _ => Nat.zero_le _)
  have hsumf : ∑' a, f a = (↑(∑ a, F a) : ℕ∞) := by
    rw [tsum_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ => (ENat.natCast_toNat (hf a)).symm
  have hsumg : ∑' b, g b = (↑(∑ b, G b) : ℕ∞) := by
    rw [tsum_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => (ENat.natCast_toNat (hg b)).symm
  rw [hsumf, hsumg, ENat.natCast_lt_natCast]
  exact hNat

end ENat
