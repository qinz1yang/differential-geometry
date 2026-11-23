/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLDiskCapRemoval
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSphereTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.Connected.RelativeSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.AlternatingPathMatchings

@[expose] public section

section CircleArcCycle

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section Cycle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLSphere_one_iUnion_union_iUnion_of_cycle {m : ℕ} {r β : Fin (m + 2) → Set E}
    {ρ σ : Fin (m + 2) → ℝ → E} (hρ : ∀ k, IsPLHomeomorphOn (ρ k) (Icc 0 1) (r k))
    (hσ : ∀ k, IsPLHomeomorphOn (σ k) (Icc 0 1) (β k)) (hσ0 : ∀ k, σ k 0 = ρ k 1)
    (hσ1 : ∀ k, σ k 1 = ρ (k + 1) 0) (hrβ : ∀ k, r k ∩ β k = {ρ k 1})
    (hβr : ∀ k, β k ∩ r (k + 1) = {σ k 1}) (hrr : ∀ k l, k ≠ l → Disjoint (r k) (r l))
    (hββ : ∀ k l, k ≠ l → Disjoint (β k) (β l))
    (hrβfar : ∀ k l, l ≠ k → l + 1 ≠ k → Disjoint (r k) (β l)) :
    IsPLSphere 1 ((⋃ k, r k) ∪ ⋃ k, β k) := by
  let f : ℕ → Fin (m + 2) := fun i => Fin.ofNat (m + 2) (i / 2)
  let A : ℕ → Set E := fun i => if i % 2 = 0 then r (f i) else β (f i)
  let γ : ℕ → ℝ → E := fun i => if i % 2 = 0 then ρ (f i) else σ (f i)
  have hAe : ∀ i, i % 2 = 0 → A i = r (f i) := fun i h => ite_eq_left h
  have hAo : ∀ i, i % 2 ≠ 0 → A i = β (f i) := fun i h => ite_eq_right h
  have hγe : ∀ i, i % 2 = 0 → γ i = ρ (f i) := fun i h => ite_eq_left h
  have hγo : ∀ i, i % 2 ≠ 0 → γ i = σ (f i) := fun i h => ite_eq_right h
  have hfv : ∀ i, i / 2 < m + 2 → (f i).val = i / 2 := fun i hi => by
    change (i / 2) % (m + 2) = i / 2
    exact Nat.mod_eq_of_lt hi
  have hfe : ∀ i, i % 2 = 0 → f (i + 1) = f i := fun i h => by
    change Fin.ofNat (m + 2) ((i + 1) / 2) = Fin.ofNat (m + 2) (i / 2)
    congr 1
    omega
  have hfo : ∀ i, i % 2 ≠ 0 → f (i + 1) = f i + 1 := fun i h => by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one]
    change ((i + 1) / 2) % (m + 2) = ((i / 2) % (m + 2) + 1) % (m + 2)
    rw [show (i + 1) / 2 = i / 2 + 1 by omega, Nat.add_mod (i / 2) 1,
      Nat.one_mod_eq_one.mpr (by omega)]
  have hlast : f (2 * m + 3) + 1 = f 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one, hfv _ (by omega), hfv _ (by omega)]
    rw [show (2 * m + 3) / 2 + 1 = m + 2 by omega, Nat.mod_self]
  have hne : ∀ i j, i / 2 < m + 2 → j / 2 < m + 2 → i / 2 ≠ j / 2 → f i ≠ f j :=
    fun i j hi hj h h' => h (by rw [← hfv i hi, ← hfv j hj, h'])
  have h := isPLSphere_one_biUnion_of_cycle (A := A) (γ := γ) (2 * m + 1)
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hγe i h, hAe i h]
        exact hρ _
      · rw [hγo i (by omega), hAo i (by omega)]
        exact hσ _)
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hγo (i + 1) (by omega), hγe i h, hfe i h]
        exact hσ0 _
      · rw [hγe (i + 1) (by omega), hγo i (by omega), hfo i (by omega)]
        exact (hσ1 _).symm)
    (by
      rw [hγo (2 * m + 1 + 2) (by omega), hγe 0 (by omega), hσ1, ← hlast])
    (fun i hi => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · rw [hAe i h, hAo (i + 1) (by omega), hγe i h, hfe i h]
        exact hrβ _
      · rw [hAo i (by omega), hAe (i + 1) (by omega), hγo i (by omega), hfo i (by omega)]
        exact hβr _)
    (by
      rw [hAe 0 (by omega), hAo (2 * m + 1 + 2) (by omega), hγe 0 (by omega), inter_comm,
        ← hlast]
      have h3 := hβr (f (2 * m + 1 + 2))
      rw [hσ1] at h3
      exact h3)
    (fun i j hj hij hne' => by
      have hi2 : i / 2 < m + 2 := by omega
      have hj2 : j / 2 < m + 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j with hj' | hj'
      · rw [hAe i hi, hAe j hj']
        exact hrr _ _ (hne i j hi2 hj2 (by omega))
      · rw [hAe i hi, hAo j (by omega)]
        refine hrβfar _ _ (hne j i hj2 hi2 (by omega)) fun h' => ?_
        have hv := congrArg Fin.val h'
        rw [Fin.val_add, Fin.val_one, hfv j hj2, hfv i hi2] at hv
        rcases Nat.lt_or_ge (j / 2 + 1) (m + 2) with h'' | h''
        · rw [Nat.mod_eq_of_lt h''] at hv
          omega
        · rw [show j / 2 + 1 = m + 2 by omega, Nat.mod_self] at hv
          exact hne' (by rw [Prod.mk.injEq]; omega)
      · rw [hAo i (by omega), hAe j hj']
        refine (hrβfar _ _ (hne i j hi2 hj2 (by omega)) fun h' => ?_).symm
        have hv := congrArg Fin.val h'
        rw [Fin.val_add, Fin.val_one, hfv j hj2, hfv i hi2,
          Nat.mod_eq_of_lt (by omega : i / 2 + 1 < m + 2)] at hv
        omega
      · rw [hAo i (by omega), hAo j (by omega)]
        exact hββ _ _ (hne i j hi2 hj2 (by omega)))
  convert h using 1
  ext x
  simp only [mem_union, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨2 * k.val, by omega, ?_⟩
      have h3 : f (2 * k.val) = k := Fin.ext (by rw [hfv _ (by omega)]; omega)
      rw [hAe _ (by omega), h3]
      exact hk
    · refine ⟨2 * k.val + 1, by omega, ?_⟩
      have h3 : f (2 * k.val + 1) = k := Fin.ext (by rw [hfv _ (by omega)]; omega)
      rw [hAo _ (by omega), h3]
      exact hk
  · rintro ⟨i, -, hx⟩
    rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
    · rw [hAe i h2] at hx
      exact Or.inl ⟨_, hx⟩
    · rw [hAo i (by omega)] at hx
      exact Or.inr ⟨_, hx⟩

end Cycle

theorem exists_split_of_runs {m : ℕ} {B₁ : Set E3} (hB₁ : IsPLBall 3 B₁)
    {H r : Fin (m + 2) → Set E3}
    {rH : Fin (m + 2) → (Fin 3 → ℝ) → E3} {ρ : Fin (m + 2) → ℝ → E3}
    (hrH : ∀ k, IsPLHomeomorphOn (rH k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H k))
    (hHB : ∀ k, H k ⊆ frontier B₁) (hHdisj : Pairwise fun k l => Disjoint (H k) (H l))
    (hρ : ∀ k, IsPLHomeomorphOn (ρ k) (Icc 0 1) (r k)) (hrB : ∀ k, r k ⊆ frontier B₁)
    (hrr : Pairwise fun k l => Disjoint (r k) (r l))
    (hout : ∀ k, r k ∩ H k = {ρ k 1}) (hin : ∀ k, r (k + 1) ∩ H k = {ρ (k + 1) 0})
    (hfar : ∀ k l, l ≠ k → l + 1 ≠ k → r k ∩ H l = ∅)
    (hbout : ∀ k, ρ k 1 ∈ rH k '' stdSimplexBoundary 2)
    (hbin : ∀ k, ρ (k + 1) 0 ∈ rH k '' stdSimplexBoundary 2) :
    ∃ (X Y : Set E3) (qX qY : (Fin 3 → ℝ) → E3) (β : Fin (m + 2) → Set E3)
      (σ τ : Fin (m + 2) → ℝ → E3),
      IsPLHomeomorphOn qX (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X ∧
      IsPLHomeomorphOn qY (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Y ∧
      X ∪ Y ∪ (⋃ k, H k) = frontier B₁ ∧ X ∩ Y = ⋃ k, r k ∧
      (∀ k, IsPLHomeomorphOn (σ k) (Icc 0 1) (β k) ∧ σ k 0 = ρ k 1 ∧ σ k 1 = ρ (k + 1) 0) ∧
      (∀ k, IsPLHomeomorphOn (τ k) (Icc 0 1) (closure (rH k '' stdSimplexBoundary 2 \ β k)) ∧
        τ k 0 = ρ k 1 ∧ τ k 1 = ρ (k + 1) 0) ∧
      (∀ k, β k ⊆ rH k '' stdSimplexBoundary 2) ∧
      (∀ k, (X ∩ H k = β k ∧ Y ∩ H k = closure (rH k '' stdSimplexBoundary 2 \ β k)) ∨
        (X ∩ H k = closure (rH k '' stdSimplexBoundary 2 \ β k) ∧ Y ∩ H k = β k)) ∧
      qX '' stdSimplexBoundary 2 = (⋃ k, r k) ∪ ⋃ k, (X ∩ H k) ∧
      qY '' stdSimplexBoundary 2 = (⋃ k, r k) ∪ ⋃ k, (Y ∩ H k) := by
  have hbH : ∀ k, rH k '' stdSimplexBoundary 2 ⊆ H k := fun k => by
    rw [← (hrH k).image_eq]
    exact image_mono fun x hx => hx.1
  have hne : ∀ k, ρ k 1 ≠ ρ (k + 1) 0 := by
    intro k h
    have h1 : ρ k 1 ∈ r k := (hρ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
    have h2 : ρ (k + 1) 0 ∈ r (k + 1) := (hρ (k + 1)).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    have hk : k ≠ k + 1 := by
      intro hk
      have hv := congrArg Fin.val hk
      rw [Fin.val_add, Fin.val_one] at hv
      rcases Nat.lt_or_ge (k.val + 1) (m + 2) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hv
        omega
      · have hk2 : k.val + 1 = m + 2 := by omega
        rw [hk2, Nat.mod_self] at hv
        omega
    exact Set.disjoint_left.mp (hrr hk) h1 (h ▸ h2)
  have harc : ∀ k, ∃ (β : Set E3) (σ τ : ℝ → E3), IsPLHomeomorphOn σ (Icc 0 1) β ∧
      σ 0 = ρ k 1 ∧ σ 1 = ρ (k + 1) 0 ∧ β ⊆ rH k '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn τ (Icc 0 1) (closure (rH k '' stdSimplexBoundary 2 \ β)) ∧
      τ 0 = ρ k 1 ∧ τ 1 = ρ (k + 1) 0 := by
    intro k
    obtain ⟨A, B', γ, δ', h⟩ := exists_arc_decomposition_of_isPLSphere_one
      ((hrH k).isPLSphere_image_stdSimplexBoundary (n := 1)) (hbout k) (hbin k) (hne k)
    obtain ⟨hγ, hδ, hγ0, hγ1, hδ0, hδ1, hAB, hABi⟩ := h
    have hcl : closure (rH k '' stdSimplexBoundary 2 \ A) = B' := by
      have hdiff : rH k '' stdSimplexBoundary 2 \ A = B' \ {δ' 0, δ' 1} := by
        rw [← hAB, hδ0, hδ1, ← hABi]
        ext z
        simp only [mem_sdiff, mem_union, mem_inter_iff]
        tauto
      rw [hdiff]
      exact hδ.closure_sdiff_endpoints zero_lt_one
    refine ⟨A, γ, δ', hγ, hγ0, hγ1, ?_, ?_, hδ0, hδ1⟩
    · rw [← hAB]
      exact subset_union_left
    · rw [hcl]
      exact hδ
  choose β σ τ hσ hσ0 hσ1 hβb hτ hτ0 hτ1 using harc
  have hβH : ∀ k, β k ⊆ H k := fun k => (hβb k).trans (hbH k)
  have hρ0 : ∀ k, ρ k 0 ∈ r k := fun k => (hρ k).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hρ1 : ∀ k, ρ k 1 ∈ r k := fun k => (hρ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hσ0m : ∀ k, σ k 0 ∈ β k := fun k => (hσ k).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hσ1m : ∀ k, σ k 1 ∈ β k := fun k => (hσ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hrβ : ∀ k, r k ∩ β k = {ρ k 1} := by
    intro k
    apply Subset.antisymm
    · rw [← hout k]
      exact inter_subset_inter_right _ (hβH k)
    · rintro z rfl
      exact ⟨hρ1 k, hσ0 k ▸ hσ0m k⟩
  have hβr : ∀ k, β k ∩ r (k + 1) = {σ k 1} := by
    intro k
    rw [hσ1 k]
    apply Subset.antisymm
    · rw [← hin k, inter_comm (β k)]
      exact inter_subset_inter_right _ (hβH k)
    · rintro z rfl
      exact ⟨hσ1 k ▸ hσ1m k, hρ0 (k + 1)⟩
  have hJ := isPLSphere_one_iUnion_union_iUnion_of_cycle hρ hσ hσ0 hσ1 hrβ hβr
    (fun k l hkl => hrr hkl) (fun k l hkl => (hHdisj hkl).mono (hβH k) (hβH l))
    (fun k l h1 h2 => by
      rw [Set.disjoint_iff_inter_eq_empty]
      exact subset_eq_empty (inter_subset_inter_right _ (hβH l)) (hfar k l h1 h2))
  set J := (⋃ k, r k) ∪ ⋃ k, β k
  have hJS : J ⊆ frontier B₁ :=
    union_subset (iUnion_subset hrB) (iUnion_subset fun k => (hβH k).trans (hHB k))
  have hends : ∀ k, ({σ k 0, σ k 1} : Set E3) ⊆ ⋃ l, r l := by
    intro k z hz
    rcases hz with rfl | hz
    · exact mem_iUnion.mpr ⟨k, hσ0 k ▸ hρ1 k⟩
    · rw [mem_singleton_iff.mp hz, hσ1 k]
      exact mem_iUnion.mpr ⟨k + 1, hρ0 (k + 1)⟩
  have hrHl : ∀ k l, r k ∩ H l ⊆ {σ l 0, σ l 1} := by
    intro k l z hz
    by_cases hlk : l = k
    · subst hlk
      rw [hout l] at hz
      rw [mem_singleton_iff.mp hz, ← hσ0 l]
      exact mem_insert _ _
    · by_cases hlk' : l + 1 = k
      · subst hlk'
        rw [hin l] at hz
        rw [mem_singleton_iff.mp hz, ← hσ1 l]
        exact mem_insert_of_mem _ (mem_singleton _)
      · rw [hfar k l hlk hlk'] at hz
        exact hz.elim
  have hHJ : ∀ k, H k ∩ J = β k := by
    intro k
    apply Subset.antisymm
    · rintro z ⟨hzH, hz | hz⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hz
        rcases hrHl l k ⟨hl, hzH⟩ with h | h
        · rw [h]
          exact hσ0m k
        · rw [mem_singleton_iff.mp h]
          exact hσ1m k
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hz
        by_cases hlk : l = k
        · rw [← hlk]
          exact hl
        · exact absurd hzH (Set.disjoint_left.mp (hHdisj hlk) (hβH l hl))
    · intro z hz
      exact ⟨hβH k hz, Or.inr (mem_iUnion.mpr ⟨k, hz⟩)⟩
  obtain ⟨X, Y, qX, qY, hqX, hqY, hXY, hXYi, hXH, hqXb, hqYb⟩ :=
    hB₁.isPLSphere_frontier.exists_split_of_circle_caps hJ hJS hrH hHB hHdisj hσ hβb hHJ
  have hJβ : J \ ⋃ k, (β k \ {σ k 0, σ k 1}) = ⋃ k, r k := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hzn⟩
      · exact hz
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
        by_contra hzr
        exact hzn (mem_iUnion.mpr ⟨k, hk, fun h => hzr (hends k h)⟩)
    · intro z hz
      refine ⟨Or.inl hz, fun h => ?_⟩
      obtain ⟨l, hl, hln⟩ := mem_iUnion.mp h
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact hln (hrHl k l ⟨hk, hβH l hl⟩)
  rw [hJβ] at hXYi hqXb hqYb
  exact ⟨X, Y, qX, qY, β, σ, τ, hqX, hqY, hXY, hXYi, fun k => ⟨hσ k, hσ0 k, hσ1 k⟩,
    fun k => ⟨hτ k, hτ0 k, hτ1 k⟩, hβb, hXH, hqXb, hqYb⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end CircleArcCycle

section CircleClosedCover

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.eq_of_mem_nhdsWithin_of_ne {J F : Set E} (hJ : IsPLSphere 1 J)
    (hF : IsClosed F) (hFJ : F ⊆ J) {a c : E} (ha : a ∈ F) (hc : c ∈ F) (hac : a ≠ c)
    (hloc : ∀ x ∈ F, x ≠ c → F ∈ 𝓝[J] x) : F = J := by
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hAB, -⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hJ (hFJ ha) (hFJ hc) hac
  obtain ⟨O, hO, haO, hOF⟩ := mem_nhdsWithin.mp (hloc a ha hac)
  have harc : ∀ {A' : Set E} {γ' : ℝ → E}, IsPLHomeomorphOn γ' (Icc 0 1) A' → γ' 0 = a →
      γ' 1 = c → A' ⊆ J → A' ⊆ F := by
    intro A' γ' hγ' h0 h1 hA'J
    have hconn : IsConnected (A' \ {a, c}) := by
      rw [← h0, ← h1]
      exact hγ'.isConnected_sdiff_endpoints zero_lt_one
    have hcl : closure (A' \ {a, c}) = A' := by
      rw [← h0, ← h1]
      exact hγ'.closure_sdiff_endpoints zero_lt_one
    have haA' : a ∈ A' := h0 ▸ hγ'.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    rcases IsPreconnected.subset_or_disjoint_of_mem_nhdsWithin hconn.isPreconnected
      (sdiff_subset.trans hA'J) hF
      (fun x hx => hloc x hx.2 fun h => hx.1.2 (Or.inr h)) with h | h
    · intro x hx
      by_cases hxa : x = a
      · exact hxa ▸ ha
      by_cases hxc : x = c
      · exact hxc ▸ hc
      exact h ⟨hx, fun h' => Or.elim h' hxa hxc⟩
    · exfalso
      have hmem : a ∈ closure (A' \ {a, c}) := by
        rw [hcl]
        exact haA'
      obtain ⟨y, hyO, hy⟩ := mem_closure_iff.mp hmem O hO haO
      exact Set.disjoint_left.mp h hy (hOF ⟨hyO, hA'J hy.1⟩)
  have hA := harc hγ hγ0 hγ1 (subset_union_left.trans hAB.subset)
  have hB := harc hδ hδ0 hδ1 (subset_union_right.trans hAB.subset)
  exact Subset.antisymm hFJ (hAB.symm.subset.trans (union_subset hA hB))

theorem IsPLSphere.eq_pair_or_eq_or_exists_arc_of_mem_nhdsWithin {J F : Set E}
    (hJ : IsPLSphere 1 J) (hF : IsClosed F) (hFJ : F ⊆ J) {a b : E} (ha : a ∈ F) (hb : b ∈ F)
    (hab : a ≠ b) (hloc : ∀ x ∈ F, x ≠ a → x ≠ b → F ∈ 𝓝[J] x) :
    F = {a, b} ∨ F = J ∨
      ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) F ∧ γ 0 = a ∧ γ 1 = b := by
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ0, hγ1, hδ0, hδ1, hAB, -⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hJ (hFJ ha) (hFJ hb) hab
  have hside : ∀ {A' : Set E} {γ' : ℝ → E}, IsPLHomeomorphOn γ' (Icc 0 1) A' → γ' 0 = a →
      γ' 1 = b → A' ⊆ J → A' \ {a, b} ⊆ F ∨ Disjoint (A' \ {a, b}) F := by
    intro A' γ' hγ' h0 h1 hA'J
    have hconn : IsConnected (A' \ {a, b}) := by
      rw [← h0, ← h1]
      exact hγ'.isConnected_sdiff_endpoints zero_lt_one
    exact IsPreconnected.subset_or_disjoint_of_mem_nhdsWithin hconn.isPreconnected
      (sdiff_subset.trans hA'J) hF
      fun x hx => hloc x hx.2 (fun h => hx.1.2 (Or.inl h)) fun h => hx.1.2 (Or.inr h)
  have hends : ∀ {A' : Set E} {γ' : ℝ → E}, IsPLHomeomorphOn γ' (Icc 0 1) A' → γ' 0 = a →
      γ' 1 = b → ({a, b} : Set E) ⊆ A' := by
    intro A' γ' hγ' h0 h1
    refine pair_subset ?_ ?_
    · exact h0 ▸ hγ'.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    · exact h1 ▸ hγ'.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hAJ : A ⊆ J := subset_union_left.trans hAB.subset
  have hBJ : B ⊆ J := subset_union_right.trans hAB.subset
  have hpair : ({a, b} : Set E) ⊆ F := pair_subset ha hb
  have hsplit : ∀ x ∈ J, x ∈ ({a, b} : Set E) ∨ x ∈ A \ {a, b} ∨ x ∈ B \ {a, b} := by
    intro x hx
    by_cases hxab : x ∈ ({a, b} : Set E)
    · exact Or.inl hxab
    · rcases hAB.symm.subset hx with hxA | hxB
      · exact Or.inr (Or.inl ⟨hxA, hxab⟩)
      · exact Or.inr (Or.inr ⟨hxB, hxab⟩)
  have harcEq : ∀ {A' B' : Set E} {γ' : ℝ → E}, IsPLHomeomorphOn γ' (Icc 0 1) A' → γ' 0 = a →
      γ' 1 = b → A' \ {a, b} ⊆ F → Disjoint (B' \ {a, b}) F →
      (∀ x ∈ J, x ∈ ({a, b} : Set E) ∨ x ∈ A' \ {a, b} ∨ x ∈ B' \ {a, b}) → F = A' := by
    intro A' B' γ' hγ' h0 h1 hA' hB' hsplit'
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · rcases hsplit' x (hFJ hx) with h | h | h
      · exact hends hγ' h0 h1 h
      · exact h.1
      · exact (Set.disjoint_left.mp hB' h hx).elim
    · by_cases hxab : x ∈ ({a, b} : Set E)
      · exact hpair hxab
      · exact hA' ⟨hx, hxab⟩
  rcases hside hγ hγ0 hγ1 hAJ with hA | hA <;> rcases hside hδ hδ0 hδ1 hBJ with hB | hB
  · refine Or.inr (Or.inl (Subset.antisymm hFJ fun x hx => ?_))
    rcases hsplit x hx with h | h | h
    · exact hpair h
    · exact hA h
    · exact hB h
  · refine Or.inr (Or.inr ⟨γ, ?_, hγ0, hγ1⟩)
    rw [harcEq hγ hγ0 hγ1 hA hB hsplit]
    exact hγ
  · refine Or.inr (Or.inr ⟨δ, ?_, hδ0, hδ1⟩)
    rw [harcEq hδ hδ0 hδ1 hB hA fun x hx => (hsplit x hx).imp_right Or.symm]
    exact hδ
  · refine Or.inl (Subset.antisymm (fun x hx => ?_) hpair)
    rcases hsplit x (hFJ hx) with h | h | h
    · exact h
    · exact (Set.disjoint_left.mp hA h hx).elim
    · exact (Set.disjoint_left.mp hB h hx).elim

theorem IsPLSphere.exists_isPLHomeomorphOn_Icc_of_cycle {J : Set E} (hJ : IsPLSphere 1 J)
    {W Ed : Type*} [Finite W] {X : W → Set E} (hX : ∀ u, IsClosed (X u))
    (hXJ : ∀ u, X u ⊆ J) (hcover : J ⊆ ⋃ u, X u) (hXne : ∀ u, X u ≠ J)
    {p : Ed → E} (hp : Function.Injective p) {inc : W → Ed → Prop}
    (hpX : ∀ u e, p e ∈ X u ↔ inc u e)
    (hmeet : ∀ u u', u ≠ u' → ∀ x ∈ X u ∩ X u', ∃ e, inc u e ∧ inc u' e ∧ x = p e)
    (hdeg : ∀ u, ∃ e₁ e₂, e₁ ≠ e₂ ∧ inc u e₁ ∧ inc u e₂)
    (hdeg₃ : ∀ u e₁ e₂ e₃, inc u e₁ → inc u e₂ → inc u e₃ → e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃)
    (hend : ∀ e, ∃ u u', u ≠ u' ∧ inc u e ∧ inc u' e)
    (hend₃ : ∀ e u₁ u₂ u₃, inc u₁ e → inc u₂ e → inc u₃ e → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃)
    {u : W} {e₁ e₂ : Ed} (he : e₁ ≠ e₂) (h₁ : inc u e₁) (h₂ : inc u e₂) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (X u) ∧ γ 0 = p e₁ ∧ γ 1 = p e₂ := by
  have hloc : ∀ {v : W} {f₁ f₂ : Ed}, f₁ ≠ f₂ → inc v f₁ → inc v f₂ →
      ∀ x ∈ X v, x ≠ p f₁ → x ≠ p f₂ → X v ∈ 𝓝[J] x := by
    intro v f₁ f₂ hf hv₁ hv₂ x hx hx₁ hx₂
    have hR : IsClosed (⋃ (v' : W) (_ : v' ≠ v), X v') :=
      isClosed_iUnion_of_finite fun v' => isClosed_iUnion_of_finite fun _ => hX v'
    have hxR : x ∉ ⋃ (v' : W) (_ : v' ≠ v), X v' := by
      intro hxR
      obtain ⟨v', hv', hxv'⟩ := mem_iUnion₂.mp hxR
      obtain ⟨g, hvg, -, hxg⟩ := hmeet v v' (Ne.symm hv') x ⟨hx, hxv'⟩
      rcases hdeg₃ v f₁ f₂ g hv₁ hv₂ hvg with h | h | h
      · exact hf h
      · exact hx₁ (hxg.trans (congrArg p h.symm))
      · exact hx₂ (hxg.trans (congrArg p h.symm))
    refine mem_nhdsWithin.mpr ⟨_, hR.isOpen_compl, hxR, fun y hy => ?_⟩
    obtain ⟨v', hyv'⟩ := mem_iUnion.mp (hcover hy.2)
    by_cases hv' : v' = v
    · rw [← hv']
      exact hyv'
    · exact absurd (mem_iUnion₂.mpr ⟨v', hv', hyv'⟩) hy.1
  have hpe : p e₁ ≠ p e₂ := fun h => he (hp h)
  rcases hJ.eq_pair_or_eq_or_exists_arc_of_mem_nhdsWithin (hX u) (hXJ u) ((hpX u e₁).mpr h₁)
    ((hpX u e₂).mpr h₂) hpe (fun x hx hx₁ hx₂ => hloc he h₁ h₂ x hx hx₁ hx₂) with
    hpair | hall | harc
  · exfalso
    obtain ⟨v, v', hvv', hv, hv'⟩ := hend e₁
    obtain ⟨u', hu'u, hu'⟩ : ∃ u', u' ≠ u ∧ inc u' e₁ := by
      by_cases hvu : v = u
      · exact ⟨v', fun h => hvv' (hvu.trans h.symm), hv'⟩
      · exact ⟨v, hvu, hv⟩
    obtain ⟨g₁, g₂, hg, hg₁, hg₂⟩ := hdeg u'
    obtain ⟨g, hge, hgu'⟩ : ∃ g, g ≠ e₁ ∧ inc u' g := by
      by_cases h : g₁ = e₁
      · exact ⟨g₂, fun h' => hg (h.trans h'.symm), hg₂⟩
      · exact ⟨g₁, h, hg₁⟩
    have hpg : p e₁ ≠ p g := fun h => hge (hp h).symm
    have hR : IsClosed (⋃ (v'' : W) (_ : v'' ≠ u ∧ v'' ≠ u'), X v'') :=
      isClosed_iUnion_of_finite fun v'' => isClosed_iUnion_of_finite fun _ => hX v''
    have hnot : p e₁ ∉ ⋃ (v'' : W) (_ : v'' ≠ u ∧ v'' ≠ u'), X v'' := by
      intro h
      obtain ⟨v'', ⟨hv''u, hv''u'⟩, hv''⟩ := mem_iUnion₂.mp h
      rcases hend₃ e₁ u u' v'' h₁ hu' ((hpX v'' e₁).mp hv'') with h' | h' | h'
      · exact hu'u h'.symm
      · exact hv''u h'.symm
      · exact hv''u' h'.symm
    have hlocu' : ∀ x ∈ X u', x ≠ p g → X u' ∈ 𝓝[J] x := by
      intro x hx hxg
      by_cases hxe : x = p e₁
      · subst hxe
        refine mem_nhdsWithin.mpr ⟨(⋃ (v'' : W) (_ : v'' ≠ u ∧ v'' ≠ u'), X v'')ᶜ ∩ {p e₂}ᶜ,
          hR.isOpen_compl.inter isOpen_compl_singleton, ⟨hnot, hpe⟩, fun y hy => ?_⟩
        obtain ⟨v'', hyv''⟩ := mem_iUnion.mp (hcover hy.2)
        by_cases hv1 : v'' = u'
        · rw [← hv1]
          exact hyv''
        by_cases hv2 : v'' = u
        · rw [hv2, hpair] at hyv''
          rcases hyv'' with h3 | h3
          · rw [h3]
            exact (hpX u' e₁).mpr hu'
          · exact absurd h3 hy.1.2
        · exact absurd (mem_iUnion₂.mpr ⟨v'', ⟨hv2, hv1⟩, hyv''⟩) hy.1.1
      · exact hloc (Ne.symm hge) hu' hgu' x hx hxe hxg
    exact hXne u' (hJ.eq_of_mem_nhdsWithin_of_ne (hX u') (hXJ u') ((hpX u' e₁).mpr hu')
      ((hpX u' g).mpr hgu') hpg hlocu')
  · exact absurd hall (hXne u)
  · exact harc

end Circle

section Model

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLCellOn_one_of_isPLHomeomorphOn_Icc {A : Set E3} {γ : ℝ → E3}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A) : IsPLCellOn 1 A {γ 0, γ 1} := by
  let L : ℝ →ᵃ[ℝ] (Fin 2 → ℝ) := AffineMap.lineMap ![1, 0] ![0, 1]
  have hL0 : ∀ t : ℝ, L t 0 = 1 - t := by
    intro t
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp
    ring
  have hL1 : ∀ t : ℝ, L t 1 = t := by
    intro t
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp
  have hLbij : BijOn L (Icc 0 1) (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) := by
    refine ⟨fun t ht => ⟨fun i => ?_, ?_⟩, fun s _ t _ hst => ?_, fun x hx => ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, hL0]
        linarith [ht.2]
      · simp only [Fin.mk_one, Fin.isValue, hL1]
        exact ht.1
    · rw [Fin.sum_univ_two, hL0, hL1]
      ring
    · have := congrFun hst 1
      rwa [hL1, hL1] at this
    · refine ⟨x 1, ⟨hx.1 1, ?_⟩, ?_⟩
      · have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
        linarith [hx.1 0]
      · funext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, hL0]
          have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
          linarith
        · simp only [Fin.mk_one, Fin.isValue, hL1]
  have hLpl : IsPLHomeomorphOn L (Icc 0 1) (Convexity.StdSimplex.coordinateSet ℝ (Fin 2)) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      ((isPiecewiseAffineOn_of_affine L isOpen_univ).mono_of_isPolyhedron
        isHPolytope_Icc.isPolyhedron (subset_univ _)) hLbij
  have hinv0 : Function.invFunOn L (Icc 0 1) ![1, 0] = 0 := by
    have h := hLbij.invOn_invFunOn.1 (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    rwa [show L 0 = ![1, 0] from AffineMap.lineMap_apply_zero _ _] at h
  have hinv1 : Function.invFunOn L (Icc 0 1) ![0, 1] = 1 := by
    have h := hLbij.invOn_invFunOn.1 (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rwa [show L 1 = ![0, 1] from AffineMap.lineMap_apply_one _ _] at h
  have hcell := isPLCellOn_id_of_isPLBall (hLpl.symm.trans hγ)
  rw [stdSimplexBoundary_one_eq_pair, image_pair] at hcell
  simpa only [Function.comp_apply, hinv0, hinv1] using hcell

end Model

end DifferentialGeometry.Topology.PiecewiseLinear

end CircleClosedCover

section CircleMarkedArcs

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_arc_between_marks_of_ne_colors
    {Q : Set E} (hQ : IsPLSphere 1 Q) {ι κ : Type*} [Finite ι]
    (q : ι → E) (hq : ∀ i, q i ∈ Q) (hinj : Function.Injective q) (c : ι → κ)
    {i₀ j₀ : ι} (hc : c i₀ ≠ c j₀) :
    ∃ (i j : ι) (β : ℝ → E), c i ≠ c j ∧
      IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1) ∧
      β 0 = q i ∧ β 1 = q j ∧ β '' Icc 0 1 ⊆ Q ∧
      (∀ k, q k ∉ β '' Ioo 0 1) ∧ IsClosed (Q \ β '' Ioo 0 1) := by
  have hij₀ : i₀ ≠ j₀ := fun h => hc (congrArg c h)
  obtain ⟨A, B, γ, δ, hγ, hδ, hγ₀, hγ₁, -, -, hAB, hAiB⟩ :=
    exists_arc_decomposition_of_isPLSphere_one hQ (hq i₀) (hq j₀) (hinj.ne hij₀)
  have hγinj := hγ.bijOn.injOn
  let T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ k, q k = γ t}
  have hTfin : T.Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_range q).subset ?_)
      (hγinj.mono fun t ht => ht.1)
    rintro _ ⟨t, ⟨-, k, hk⟩, rfl⟩
    exact ⟨k, hk⟩
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, i₀, hγ₀.symm⟩
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, j₀, hγ₁.symm⟩
  obtain ⟨b, ⟨hbT, j, hj, hjc⟩, hbmin⟩ :=
    Set.exists_min_image {t | t ∈ T ∧ ∃ k, q k = γ t ∧ c k ≠ c i₀} id
      (hTfin.subset fun _ ht => ht.1) ⟨1, h1T, j₀, hγ₁.symm, hc.symm⟩
  have hb0 : 0 < b := by
    by_contra h
    have hb : b = 0 := le_antisymm (not_lt.mp h) hbT.1.1
    exact hjc (congrArg c (hinj (hj.trans (hb ▸ hγ₀))))
  obtain ⟨a, ⟨haT, hab⟩, hamax⟩ :=
    Set.exists_max_image {t | t ∈ T ∧ t < b} id
      (hTfin.subset fun _ ht => ht.1) ⟨0, h0T, hb0⟩
  obtain ⟨i, hi⟩ := haT.2
  have hic : c i = c i₀ := by
    by_contra h
    have hba : b ≤ a := hbmin a ⟨haT, i, hi, h⟩
    exact (not_le_of_gt hab) hba
  have hcolors : c i ≠ c j := fun hij => hjc (hij.symm.trans hic)
  have hsubI : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc haT.1.1 hbT.1.2
  obtain ⟨σ, hσ, hσ₀, hσ₁⟩ :=
    exists_isPLHomeomorphOn_Icc_map_endpoints (by norm_num : (0 : ℝ) < 1) hab
  have hγab := hγ.restrict (isHPolytope_Icc (a := a) (b := b)).isPolyhedron hsubI
  have hβ := hσ.trans hγab
  have hβIoo : (γ ∘ σ) '' Ioo 0 1 = γ '' Ioo a b := by
    rw [hβ.image_Ioo_eq_sdiff_endpoints (by norm_num : (0 : ℝ) < 1),
      hγab.image_Ioo_eq_sdiff_endpoints hab]
    simp only [Function.comp_apply, hσ₀, hσ₁]
  refine ⟨i, j, γ ∘ σ, hcolors, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hβ.image_eq]
    exact hβ
  · simpa only [Function.comp_apply, hσ₀] using hi.symm
  · simpa only [Function.comp_apply, hσ₁] using hj.symm
  · rw [hβ.image_eq, ← hAB]
    exact (image_mono hsubI).trans (hγ.image_eq.subset.trans subset_union_left)
  · intro k hk
    rw [hβIoo] at hk
    obtain ⟨t, ht, hkt⟩ := hk
    have htT : t ∈ T := ⟨hsubI (Ioo_subset_Icc_self ht), k, hkt.symm⟩
    have hta : t ≤ a := hamax t ⟨htT, ht.2⟩
    exact (not_le_of_gt ht.1) hta
  · have heq : Q \ (γ ∘ σ) '' Ioo 0 1 = B ∪ γ '' Icc 0 a ∪ γ '' Icc b 1 := by
      rw [hβIoo]
      ext z
      constructor
      · rintro ⟨hzQ, hzn⟩
        rw [← hAB] at hzQ
        rcases hzQ with hzA | hzB
        · obtain ⟨t, ht, rfl⟩ := hγ.bijOn.surjOn hzA
          by_cases hta : t ≤ a
          · exact Or.inl (Or.inr ⟨t, ⟨ht.1, hta⟩, rfl⟩)
          · by_cases htb : b ≤ t
            · exact Or.inr ⟨t, ⟨htb, ht.2⟩, rfl⟩
            · exact (hzn ⟨t, ⟨lt_of_not_ge hta, lt_of_not_ge htb⟩, rfl⟩).elim
        · exact Or.inl (Or.inl hzB)
      · rintro ((hzB | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        · refine ⟨by rw [← hAB]; exact Or.inr hzB, ?_⟩
          rintro ⟨t, ht, rfl⟩
          have htI : t ∈ Icc (0 : ℝ) 1 := hsubI (Ioo_subset_Icc_self ht)
          have hmem : γ t ∈ A ∩ B := ⟨hγ.bijOn.mapsTo htI, hzB⟩
          rw [hAiB, ← hγ₀, ← hγ₁] at hmem
          rcases hmem with h0 | h1
          · have ht0 : t = 0 := hγinj htI ⟨le_rfl, zero_le_one⟩ h0
            linarith [ht.1, haT.1.1]
          · have ht1 : t = 1 := hγinj htI ⟨zero_le_one, le_rfl⟩ h1
            linarith [ht.2, hbT.1.2]
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans haT.1.2⟩
          refine ⟨by rw [← hAB]; exact Or.inl (hγ.bijOn.mapsTo htI), ?_⟩
          rintro ⟨t', ht', hγt⟩
          have htt : t' = t := hγinj (hsubI (Ioo_subset_Icc_self ht')) htI hγt
          linarith [ht'.1, ht.2]
        · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hbT.1.1.trans ht.1, ht.2⟩
          refine ⟨by rw [← hAB]; exact Or.inl (hγ.bijOn.mapsTo htI), ?_⟩
          rintro ⟨t', ht', hγt⟩
          have htt : t' = t := hγinj (hsubI (Ioo_subset_Icc_self ht')) htI hγt
          linarith [ht'.2, ht.1]
    rw [heq]
    have hBc : IsClosed B :=
      ((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hδ).isPolyhedron.isClosed
    refine (hBc.union ?_).union ?_
    · exact (isCompact_Icc.image_of_continuousOn
        (hγ.isPiecewiseAffineOn.continuousOn.mono (Icc_subset_Icc le_rfl haT.1.2))).isClosed
    · exact (isCompact_Icc.image_of_continuousOn
        (hγ.isPiecewiseAffineOn.continuousOn.mono (Icc_subset_Icc hbT.1.1 le_rfl))).isClosed

end DifferentialGeometry.Topology.PiecewiseLinear

end CircleMarkedArcs

section CircleOrderAdjacency

namespace Fin

theorem exists_common_adjacent_pair_of_same_parity_noninterleaving {n : ℕ}
    (hn : 1 < n) (p : Fin n ≃ Fin n)
    (hnc : ∀ i j k l : Fin n, i.val + 1 = j.val → k.val + 1 = l.val →
      i.val % 2 = k.val % 2 →
      ¬ (min (p i) (p j) < min (p k) (p l) ∧
        min (p k) (p l) < max (p i) (p j) ∧
        max (p i) (p j) < max (p k) (p l))) :
    ∃ i j : Fin n, i.val + 1 = j.val ∧
      ((p i).val + 1 = (p j).val ∨ (p j).val + 1 = (p i).val) := by
  apply exists_common_adjacent_pair_of_noncrossing_alternation hn p
  intro c a b hab hba hab'
  let x := p.symm a
  let y := alternatingNeighbor c x
  let z := p.symm b
  let w := alternatingNeighbor c z
  have hxy : p x < p y := by
    simpa only [x, y, p.apply_symm_apply] using hab.trans hba
  have hzw : p z < p w := by
    simpa only [z, w, p.apply_symm_apply] using hba.trans hab'
  have hnx : x ≠ y := fun h => hxy.ne (congrArg p h)
  have hnz : z ≠ w := fun h => hzw.ne (congrArg p h)
  have hcross : min (p x) (p y) < min (p z) (p w) ∧
      min (p z) (p w) < max (p x) (p y) ∧
      max (p x) (p y) < max (p z) (p w) := by
    rw [min_eq_left hxy.le, max_eq_right hxy.le, min_eq_left hzw.le, max_eq_right hzw.le]
    simpa only [x, y, z, w, p.apply_symm_apply] using And.intro hab (And.intro hba hab')
  rcases (alternatingNeighbor_eq_and_ne_iff c x y).mp ⟨rfl, hnx⟩ with
    ⟨hcx, hxy⟩ | ⟨hcy, hyx⟩
  · rcases (alternatingNeighbor_eq_and_ne_iff c z w).mp ⟨rfl, hnz⟩ with
      ⟨hcz, hzw⟩ | ⟨hcw, hwz⟩
    · exact hnc x y z w hxy hzw (hcx.trans hcz.symm) hcross
    · apply hnc x y w z hxy hwz (hcx.trans hcw.symm)
      simpa only [min_comm, max_comm] using hcross
  · rcases (alternatingNeighbor_eq_and_ne_iff c z w).mp ⟨rfl, hnz⟩ with
      ⟨hcz, hzw⟩ | ⟨hcw, hwz⟩
    · apply hnc y x z w hyx hzw (hcy.trans hcz.symm)
      simpa only [min_comm, max_comm] using hcross
    · apply hnc y x w z hyx hwz (hcy.trans hcw.symm)
      simpa only [min_comm, max_comm] using hcross

end Fin

namespace Equiv

theorem exists_common_adjacent_labels_of_same_parity_noninterleaving
    {α : Type*} {n : ℕ} (hn : 1 < n) (σA σB : Fin n ≃ α)
    (hnc : ∀ i j k l : Fin n, i.val + 1 = j.val → k.val + 1 = l.val →
      i.val % 2 = k.val % 2 →
      ¬ (min (σA.symm (σB i)) (σA.symm (σB j)) <
          min (σA.symm (σB k)) (σA.symm (σB l)) ∧
        min (σA.symm (σB k)) (σA.symm (σB l)) <
          max (σA.symm (σB i)) (σA.symm (σB j)) ∧
        max (σA.symm (σB i)) (σA.symm (σB j)) <
          max (σA.symm (σB k)) (σA.symm (σB l)))) :
    ∃ a₀ a₁ b₀ b₁ : Fin n, a₀.val + 1 = a₁.val ∧ b₀.val + 1 = b₁.val ∧
      ((σA a₀ = σB b₀ ∧ σA a₁ = σB b₁) ∨
        (σA a₀ = σB b₁ ∧ σA a₁ = σB b₀)) := by
  let p := σB.trans σA.symm
  obtain ⟨b₀, b₁, hb, ha | ha⟩ :=
    Fin.exists_common_adjacent_pair_of_same_parity_noninterleaving hn p hnc
  · exact ⟨p b₀, p b₁, b₀, b₁, ha, hb,
      Or.inl ⟨σA.apply_symm_apply (σB b₀), σA.apply_symm_apply (σB b₁)⟩⟩
  · exact ⟨p b₁, p b₀, b₀, b₁, ha, hb,
      Or.inr ⟨σA.apply_symm_apply (σB b₁), σA.apply_symm_apply (σB b₀)⟩⟩

end Equiv

end CircleOrderAdjacency
