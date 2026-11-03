module

public import DifferentialGeometry.External.Schoenflies.Plane
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

open Set

namespace Schoenflies

theorem exists_isOpen_inter_iUnion_range_eq {ι : Type*} [Finite ι]
    (γ : ι → AddCircle (1 : ℝ) → Plane)
    (hγ : ∀ i, Topology.IsEmbedding (γ i))
    (hdisj : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (i : ι) :
    ∃ O : Set Plane, IsOpen O ∧ O ∩ (⋃ j, range (γ j)) = range (γ i) := by
  classical
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let O : Set Plane := (⋃ j : {j // j ≠ i}, range (γ j.val))ᶜ
  have hclosed : IsClosed (⋃ j : {j // j ≠ i}, range (γ j.val)) := by
    apply isClosed_iUnion_of_finite
    intro j
    exact (isCompact_range (hγ j.val).continuous).isClosed
  refine ⟨O, hclosed.isOpen_compl, ?_⟩
  ext x
  constructor
  · rintro ⟨hxO, hxU⟩
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxU
    by_cases hji : j = i
    · exact hji ▸ hxj
    · exact False.elim (hxO (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩))
  · intro hx
    refine ⟨?_, mem_iUnion.mpr ⟨i, hx⟩⟩
    intro hxO
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hxO
    exact disjoint_left.mp (hdisj j.property) hxj hx

end Schoenflies
