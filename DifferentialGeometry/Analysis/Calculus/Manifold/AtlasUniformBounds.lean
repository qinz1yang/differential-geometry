module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Group.Real

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Calculus.Manifold

theorem exists_uniform_bound_on_pairwise_partitionOfUnity_supports
    {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {ι : Type*} [Finite ι] {U : ι → Set M}
    (ρ : ι → C(M, ℝ)) (hρ : ∀ i, tsupport (ρ i) ⊆ U i)
    {f : ι → ι → M → ℝ} (hf : ∀ i j, ContinuousOn (f i j) (U i ∩ U j)) :
    ∃ C, 0 ≤ C ∧ ∀ i j x, x ∈ tsupport (ρ i) ∩ tsupport (ρ j) → |f i j x| ≤ C := by
  classical
  let s : Finset ι := @Finset.univ ι (Fintype.ofFinite ι)
  have hK : ∀ i j, IsCompact (tsupport (ρ i) ∩ tsupport (ρ j)) := by
    intro i j
    exact (isClosed_tsupport (ρ i)).isCompact.inter_right (isClosed_tsupport (ρ j))
  have hcont : ∀ i j, ContinuousOn (f i j) (tsupport (ρ i) ∩ tsupport (ρ j)) := by
    intro i j
    exact (hf i j).mono (Set.inter_subset_inter (hρ i) (hρ j))
  choose c hc using fun i j => (hK i j).exists_bound_of_continuousOn (E := ℝ) (hcont i j)
  refine ⟨s.sum (fun i => s.sum (fun j => max (c i j) 0)), ?_, ?_⟩
  · exact Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => le_max_right _ _
  · intro i j x hx
    have hnorm : ‖f i j x‖ ≤ c i j := hc i j x hx
    have hbound : |f i j x| ≤ max (c i j) 0 := by
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (le_max_left _ _)
    have hinner : max (c i j) 0 ≤ s.sum (fun j => max (c i j) 0) :=
      Finset.single_le_sum (fun j _ => le_max_right _ _) (by simp [s])
    have houter : s.sum (fun j => max (c i j) 0) ≤ s.sum (fun i => s.sum (fun j => max (c i j) 0)) :=
      Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => le_max_right _ _)
        (by simp [s])
    exact hbound.trans (hinner.trans houter)

end DifferentialGeometry.Analysis.Calculus.Manifold
