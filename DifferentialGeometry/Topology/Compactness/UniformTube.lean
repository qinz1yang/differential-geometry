module

public import DifferentialGeometry.Topology.Compactness.TimeInterval

@[expose] public section

open Set Filter Topology

namespace DifferentialGeometry.Topology

theorem exists_pos_forall_prod_Icc_mem_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set X} (hK : IsCompact K) {f : X × ℝ → Y}
    (hf : ContinuousOn f (K ×ˢ Icc (-1 : ℝ) 1)) {O : Set Y} (hO : IsOpen O)
    (h0 : ∀ x ∈ K, f (x, 0) ∈ O) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ x ∈ K, ∀ t ∈ Icc (-s) s, f (x, t) ∈ O := by
  have hfpos : ContinuousOn f (K ×ˢ Icc (0 : ℝ) 1) :=
    hf.mono (prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) le_rfl))
  obtain ⟨sp, hsp, hsp1, hposp⟩ :=
    hK.exists_Icc_mapsTo_of_continuousOn (t₀ := 0) (T := 1) (by norm_num) hO hfpos h0
  have hfneg : ContinuousOn (fun p : X × ℝ => f (p.1, -p.2)) (K ×ˢ Icc (0 : ℝ) 1) := by
    refine hf.comp (continuous_fst.prodMk continuous_snd.neg).continuousOn ?_
    intro p hp
    rcases hp with ⟨hpK, hpI⟩
    refine ⟨hpK, ?_⟩
    change -p.2 ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith [hpI.1, hpI.2]
  obtain ⟨sn, hsn, -, hposn⟩ :=
    hK.exists_Icc_mapsTo_of_continuousOn (t₀ := 0) (T := 1) (by norm_num) hO hfneg
      (by simpa using h0)
  refine ⟨min sp sn, lt_min hsp hsn, ?_, ?_⟩
  · exact (min_le_left _ _).trans (by linarith [hsp1])
  · intro x hx t ht
    by_cases ht0 : 0 ≤ t
    · have hmem : t ∈ Icc (0 : ℝ) (0 + sp) := by
        constructor <;> linarith [ht0, ht.2, min_le_left sp sn]
      exact hposp x hx t hmem
    · have htneg : 0 ≤ -t := neg_nonneg.mpr (le_of_not_ge ht0)
      have htle : -t ≤ sn := by
        have hle : -t ≤ min sp sn := by linarith [ht.1]
        exact hle.trans (min_le_right _ _)
      have hmem : -t ∈ Icc (0 : ℝ) (0 + sn) := by
        constructor <;> linarith [htneg, htle]
      have h := hposn x hx (-t) hmem
      simpa using h

end DifferentialGeometry.Topology
