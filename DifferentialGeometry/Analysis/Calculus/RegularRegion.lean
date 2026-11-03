module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.NhdsWithin
public import DifferentialGeometry.Topology.Compactness.FiniteReplacement

@[expose] public section

open Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem interior_frontier_iff_of_local_regular_superlevel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D N : Set E} {H : E → ℝ} (hD : IsClosed D) (hN : IsOpen N)
    (hH : Continuous H) (hreg : ∀ p ∈ N, H p = 0 → fderiv ℝ H p ≠ 0)
    (heq : ∀ p ∈ N, p ∈ D ↔ 0 ≤ H p) :
    ∀ p ∈ N, (p ∈ interior D ↔ 0 < H p) ∧
      (p ∈ frontier D ↔ H p = 0) := by
  intro p hp
  have hi : p ∈ interior D ↔ 0 < H p := by
    constructor
    · intro hi
      have hle : 0 ≤ H p := (heq p hp).mp (interior_subset hi)
      by_contra hn
      have hz : H p = 0 := le_antisymm (le_of_not_gt hn) hle
      have hmin : IsLocalMin H p := by
        filter_upwards [hN.mem_nhds hp, mem_interior_iff_mem_nhds.mp hi] with q hqN hqD
        change H p ≤ H q
        rw [hz]
        exact (heq q hqN).mp hqD
      exact hreg p hp hz hmin.fderiv_eq_zero
    · intro hpos
      apply interior_mono (s := N ∩ {q | 0 < H q}) (t := D)
        (fun q hq => (heq q hq.1).mpr hq.2.le)
      rw [(hN.inter (isOpen_lt continuous_const hH)).interior_eq]
      exact ⟨hp, hpos⟩
  refine ⟨hi, ?_⟩
  rw [hD.frontier_eq]
  change (p ∈ D ∧ p ∉ interior D) ↔ H p = 0
  rw [heq p hp, hi, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem isCompact_finite_disjoint_regular_superlevel_replacement
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite ι]
    {D : Set X} {U N K : ι → Set X} {H : ι → X → ℝ}
    (hD : IsCompact D) (hU : ∀ i, IsOpen (U i)) (hN : ∀ i, IsOpen (N i))
    (hK : ∀ i, IsCompact (K i)) (hNK : ∀ i, N i ⊆ K i) (hKU : ∀ i, K i ⊆ U i)
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hH : ∀ i, Continuous (H i))
    (hreg : ∀ i p, p ∈ U i → H i p = 0 → fderiv ℝ (H i) p ≠ 0)
    (heq : ∀ i p, p ∈ U i → p ∉ N i → (p ∈ D ↔ 0 ≤ H i p)) :
    let D' := (D \ ⋃ i, N i) ∪ ⋃ i, K i ∩ {p | 0 ≤ H i p}
    IsCompact D' ∧
      (∀ i p, p ∈ U i → (p ∈ D' ↔ 0 ≤ H i p) ∧
        (p ∈ interior D' ↔ 0 < H i p) ∧ (p ∈ frontier D' ↔ H i p = 0)) ∧
      (∀ p, p ∉ ⋃ i, K i → (p ∈ D' ↔ p ∈ D)) := by
  have hA : ∀ i, IsClosed {p : X | 0 ≤ H i p} :=
    fun i => isClosed_le continuous_const (hH i)
  obtain ⟨hD', hlocal, hout⟩ := Set.isCompact_finite_disjoint_replacement
    (D := D) (U := U) (N := N) (K := K) (A := fun i => {p : X | 0 ≤ H i p})
    hD hN hK hA hNK hKU hdisj (fun i p hp => (heq i p hp.1 hp.2).symm)
  have hsides (i) := interior_frontier_iff_of_local_regular_superlevel hD'.isClosed (hU i)
    (hH i) (fun p hp hz => hreg i p hp hz) (hlocal i)
  exact ⟨hD', fun i p hp => ⟨hlocal i p hp, hsides i p hp⟩, hout⟩

end DifferentialGeometry.Analysis

namespace DifferentialGeometry

theorem frontier_inter_sublevel_eq_union_levels
    {M : Type*} [TopologicalSpace M] {f g : M → ℝ}
    (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hfa : ∀ x, f x = a → g x < b)
    (hgb : ∀ x, g x = b → f x < a)
    (hf_gt : ∀ x, f x = a → ∃ᶠ y in 𝓝 x, a < f y)
    (hg_gt : ∀ x, g x = b → ∃ᶠ y in 𝓝 x, b < g y) :
    frontier {x | f x ≤ a ∧ g x ≤ b} = {x | f x = a} ∪ {x | g x = b} := by
  have hS : IsClosed {x : M | f x ≤ a ∧ g x ≤ b} :=
    (isClosed_le hf continuous_const).inter (isClosed_le hg continuous_const)
  ext p
  constructor
  · intro hp
    have hpS : p ∈ {x : M | f x ≤ a ∧ g x ≤ b} := hS.frontier_subset hp
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or] at hc
    have hflt : f p < a := lt_of_le_of_ne hpS.1 hc.1
    have hglt : g p < b := lt_of_le_of_ne hpS.2 hc.2
    exact hp.2 (mem_interior.2 ⟨{x : M | f x < a ∧ g x < b},
      fun q hq => ⟨hq.1.le, hq.2.le⟩,
      (isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const),
      ⟨hflt, hglt⟩⟩)
  · intro hp
    rw [hS.frontier_eq]
    refine ⟨?_, ?_⟩
    · rcases hp with hp | hp
      · exact ⟨hp.le, (hfa p hp).le⟩
      · exact ⟨(hgb p hp).le, hp.le⟩
    · intro hi
      rcases hp with hp | hp
      · obtain ⟨y, hy, hyS⟩ := ((hf_gt p hp).and_eventually
          (isOpen_interior.mem_nhds hi)).exists
        exact absurd (interior_subset hyS).1 (not_le.mpr hy)
      · obtain ⟨y, hy, hyS⟩ := ((hg_gt p hp).and_eventually
          (isOpen_interior.mem_nhds hi)).exists
        exact absurd (interior_subset hyS).2 (not_le.mpr hy)

end DifferentialGeometry
