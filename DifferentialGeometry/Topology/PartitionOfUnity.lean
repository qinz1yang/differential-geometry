module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Algebra.Module.BigOperators

@[expose] public section

open Set

namespace PartitionOfUnity

theorem exists_finset_sum_smul_eq
    {A ι F : Type*} [TopologicalSpace A] [AddCommMonoid F] [Module Real F]
    {s : Set A} (rho : PartitionOfUnity ι A s) {f : A → F}
    (hc : HasCompactSupport f) (hs : Function.support f ⊆ s) :
    ∃ t : Finset ι, ∀ x, ∑ i ∈ t, rho i x • f x = f x := by
  classical
  let t := (rho.locallyFinite.closure.finite_nonempty_inter_compact hc).toFinset
  refine ⟨t, fun x => ?_⟩
  by_cases hfx : f x = 0
  · simp only [hfx, smul_zero, Finset.sum_const_zero]
  · have hxs := subset_tsupport f hfx
    have hsub : rho.finsupport x ⊆ t := by
      intro i hi
      have hix : x ∈ tsupport (rho i) := subset_tsupport _ ((rho.mem_finsupport x).mp hi)
      exact (Set.Finite.mem_toFinset _).mpr ⟨x, hix, hxs⟩
    rw [← Finset.sum_smul, rho.sum_finsupport' (hs hfx) hsub, one_smul]

end PartitionOfUnity

namespace DifferentialGeometry.Topology

theorem exists_continuous_gate {M H : Type*} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup H] (F : M → H) (hF : Continuous F) (A : Set M)
    (hA : IsOpen A) (T : Set H) (hT : IsClosed T) (hloc : ∀ p, F p ∈ T → p ∈ A) :
    ∃ G : H → ℝ, Continuous G ∧ T ⊆ {z | (1 / 2 : ℝ) ≤ G z} ∧ ∀ p ∉ A, G (F p) = 0 := by
  have hK : IsClosed (F '' Aᶜ) := (hA.isClosed_compl.isCompact.image hF).isClosed
  have hd : Disjoint (F '' Aᶜ) T := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpT
    exact hp (hloc p hpT)
  obtain ⟨G, hG0, hG1, -⟩ := exists_continuous_zero_one_of_isClosed hK hT hd
  refine ⟨G, G.continuous, fun z hz => ?_, fun p hp => hG0 ⟨p, hp, rfl⟩⟩
  have h1 : G z = 1 := hG1 hz
  exact (by rw [h1]; norm_num : (1 / 2 : ℝ) ≤ G z)

end DifferentialGeometry.Topology
