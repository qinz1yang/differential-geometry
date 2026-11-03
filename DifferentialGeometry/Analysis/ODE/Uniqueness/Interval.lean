module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis

theorem eqOn_Icc_of_local_forward_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    {u v : ℝ → X} {s T : ℝ}
    (hu : ContinuousOn u (Icc s T)) (hv : ContinuousOn v (Icc s T))
    (hs : u s = v s)
    (hlocal : ∀ t ∈ Icc s T, u t = v t →
      ∃ δ > 0, ∀ τ ∈ Icc t (min T (t + δ)), u τ = v τ) :
    EqOn u v (Icc s T) := by
  let A : Set ℝ := {t | u t = v t}
  have hAclosed : IsClosed (A ∩ Icc s T) := by
    simpa only [A, inter_comm, Set.inter_def, Set.mem_ofPred_eq] using
      (isClosed_Icc.isClosed_eq hu hv)
  have hsub : Icc s T ⊆ A := by
    apply hAclosed.Icc_subset_of_forall_mem_nhdsWithin hs
    intro t ht
    obtain ⟨δ, hδ, hagree⟩ := hlocal t ⟨ht.2.1, ht.2.2.le⟩ ht.1
    refine Filter.mem_of_superset (x := Ioo t (min T (t + δ))) (y := A) ?_ ?_
    · exact Ioo_mem_nhdsGT (lt_min ht.2.2 (lt_add_of_pos_right t hδ))
    · intro τ hτ
      exact hagree τ ⟨hτ.1.le, hτ.2.le⟩
  intro t ht
  exact hsub ht

end DifferentialGeometry.Analysis
