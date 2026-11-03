module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem eqOn_Icc_of_local_eqOn_of_eq_at {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℝ → X} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h0 : f a = g a)
    (hloc : ∀ s ∈ Ico a b, f s = g s →
      ∃ δ > 0, EqOn f g (Icc s (min b (s + δ)))) :
    EqOn f g (Icc a b) := by
  by_cases hab : a ≤ b
  · let A : Set ℝ := {t | t ∈ Icc a b ∧ EqOn f g (Icc a t)}
    have hAne : A.Nonempty := ⟨a, by
      refine ⟨⟨le_rfl, hab⟩, ?_⟩
      intro t ht
      rw [Icc_self] at ht
      rw [ht]
      exact h0⟩
    have hAbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
    let L := sSup A
    have hLclosure : L ∈ closure A := csSup_mem_closure hAne hAbdd
    have hCclosed : IsClosed {t | t ∈ Icc a b ∧ f t = g t} :=
      isClosed_Icc.isClosed_eq hf hg
    have hAsub : A ⊆ {t | t ∈ Icc a b ∧ f t = g t} := by
      intro t ht
      exact ⟨ht.1, ht.2 ⟨ht.1.1, le_rfl⟩⟩
    have hLC : L ∈ {t | t ∈ Icc a b ∧ f t = g t} :=
      hCclosed.closure_subset_iff.mpr hAsub hLclosure
    have hLA : L ∈ A := by
      refine ⟨hLC.1, ?_⟩
      intro t ht
      rcases lt_or_eq_of_le ht.2 with hlt | heq
      · obtain ⟨u, huA, htu⟩ := (lt_csSup_iff hAbdd hAne).mp hlt
        exact huA.2 ⟨ht.1, htu.le⟩
      · exact heq ▸ hLC.2
    have hLb : L ≤ b := hLC.1.2
    have hL_eq : L = b := by
      by_contra hne
      have hLlt : L < b := lt_of_le_of_ne hLb hne
      obtain ⟨δ, hδ, hagree⟩ := hloc L ⟨hLC.1.1, hLlt⟩ hLC.2
      have hnew : min b (L + δ) ∈ A := by
        refine ⟨⟨le_min hab (by linarith [hLC.1.1, hδ]), min_le_left b (L + δ)⟩, ?_⟩
        intro t ht
        rcases le_total t L with hle | hle
        · exact hLA.2 ⟨ht.1, hle⟩
        · exact hagree ⟨hle, ht.2⟩
      have hbound : min b (L + δ) ≤ L := le_csSup hAbdd hnew
      have hgt : L < min b (L + δ) := lt_min hLlt (by linarith [hδ])
      linarith [hbound, hgt]
    intro t ht
    exact hLA.2 (by simpa [hL_eq] using ht)
  · intro t ht
    linarith [ht.1, ht.2, not_le.mp hab]

theorem eqOn_Icc_of_local_eqOn {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℝ → X} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (h0 : f a = g a)
    (hloc : ∀ s ∈ Ico a b, ∃ δ > 0, EqOn f g (Icc s (min b (s + δ)))) :
    EqOn f g (Icc a b) :=
  eqOn_Icc_of_local_eqOn_of_eq_at hf hg h0 fun s hs _ => hloc s hs

end DifferentialGeometry.Topology
