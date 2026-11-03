module

public import Mathlib.Topology.UniformSpace.Basic
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

open Filter Set
open scoped Uniformity Topology

theorem IsPreconnected.exists_chain {α : Type*} [UniformSpace α] {C : Set α}
    (hC : IsPreconnected C) {x y : α} (hx : x ∈ C) (hy : y ∈ C)
    {U : Set (α × α)} (hU : U ∈ 𝓤 α) :
    ∃ (m : ℕ) (c : ℕ → α), c 0 = x ∧ c m = y ∧ (∀ i ≤ m, c i ∈ C) ∧
      ∀ i < m, (c i, c (i + 1)) ∈ U := by
  classical
  obtain ⟨W, hW, hWopen, _, hWU⟩ := comp_open_symm_mem_uniformity_sets hU
  let A : Set α := {z | z ∈ C ∧ ∃ (m : ℕ) (c : ℕ → α), c 0 = x ∧ c m = z ∧
    (∀ i ≤ m, c i ∈ C) ∧ ∀ i < m, (c i, c (i + 1)) ∈ W}
  let B : Set C := {z | (z : α) ∈ A}
  have hxA : x ∈ A := by
    refine ⟨hx, 0, fun _ => x, rfl, rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      simpa only [hi0] using hx
    · intro i hi
      omega
  have hstep : ∀ {z q : α}, z ∈ A → q ∈ C → (z, q) ∈ W → q ∈ A := by
    rintro z q ⟨_, m, c, hc0, hcm, hcC, hcd⟩ hqC hzq
    refine ⟨hqC, m + 1, fun i => if i ≤ m then c i else q, ?_, ?_, ?_, ?_⟩
    · simpa only [Nat.zero_le, ↓reduceIte] using hc0
    · simp only [Nat.not_succ_le_self, ↓reduceIte]
    · intro i hi
      by_cases him : i ≤ m
      · simp only [him, ↓reduceIte]
        exact hcC i him
      · simp only [him, ↓reduceIte]
        exact hqC
    · intro i hi
      by_cases hi1 : i + 1 ≤ m
      · have him : i ≤ m := by omega
        simp only [hi1, him, ↓reduceIte]
        exact hcd i (by omega)
      · have him : i = m := by omega
        subst him
        simp only [le_refl, ↓reduceIte, Nat.not_succ_le_self]
        rw [hcm]
        exact hzq
  have hAopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    change (z : α) ∈ A at hz
    have hO : {q : C | ((z : α), (q : α)) ∈ W} ∈ 𝓝 z :=
      (hWopen.preimage (continuous_const.prodMk continuous_subtype_val)).mem_nhds
        (refl_mem_uniformity hW)
    exact mem_of_superset hO fun q hq => hstep hz q.property hq
  have hAclosed : IsClosed B := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    change (z : α) ∈ A
    let O : Set C := {q | ((q : α), (z : α)) ∈ W}
    have hO : IsOpen O :=
      hWopen.preimage (continuous_subtype_val.prodMk continuous_const)
    have hzO : z ∈ O := refl_mem_uniformity hW
    obtain ⟨q, hqO, hqA⟩ := mem_closure_iff.mp hz O hO hzO
    exact hstep hqA z.property hqO
  have hpre : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  have hBuniv : B = univ :=
    @IsClopen.eq_univ C _ hpre B ⟨hAclosed, hAopen⟩ ⟨⟨x, hx⟩, hxA⟩
  have hyA : y ∈ A := by
    have hy' : (⟨y, hy⟩ : C) ∈ B := by
      rw [hBuniv]
      exact mem_univ _
    exact hy'
  obtain ⟨-, m, c, hc0, hcm, hcC, hcd⟩ := hyA
  have hWsubU : W ⊆ U := (subset_comp_self_of_mem_uniformity hW).trans hWU
  exact ⟨m, c, hc0, hcm, hcC, fun i hi => hWsubU (hcd i hi)⟩
