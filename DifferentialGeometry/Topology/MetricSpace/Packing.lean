module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal ENNReal

namespace DifferentialGeometry.Topology

theorem Finset.card_le_of_cover_ball_of_separated {X : Type*} [PseudoMetricSpace X]
    {S A : Finset X} {r : ℝ}
    (hcover : ∀ y ∈ S, ∃ q ∈ A, dist y q < r)
    (hsep : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → 3 * r ≤ dist y z) :
    S.card ≤ A.card := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨y0, hy0⟩ := hS
    obtain ⟨q0, -, hq0⟩ := hcover y0 hy0
    have hr : 0 < r := lt_of_le_of_lt dist_nonneg hq0
    choose f hfA hfr using hcover
    let g : S → A := fun y => ⟨f y y.2, hfA y y.2⟩
    have hg : Function.Injective g := by
      intro y z hyz
      apply Subtype.ext
      by_contra hne
      have hval : f y y.2 = f z z.2 := congrArg Subtype.val hyz
      have hy : dist (y : X) (f z z.2) < r := by
        have := hfr y y.2
        rwa [hval] at this
      have hz : dist (z : X) (f z z.2) < r := hfr z z.2
      have ht : dist (y : X) (z : X) < r + r := by
        calc
          dist (y : X) (z : X) ≤ dist (y : X) (f z z.2) + dist (f z z.2) (z : X) :=
            dist_triangle _ _ _
          _ = dist (y : X) (f z z.2) + dist (z : X) (f z z.2) := by
            rw [dist_comm (f z z.2) (z : X)]
          _ < r + r := add_lt_add hy hz
      have hle := hsep (y : X) y.2 (z : X) z.2 hne
      linarith
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

end DifferentialGeometry.Topology

namespace Metric

theorem edist_le_of_pairwiseDisjoint_eball {X : Type*} [EMetricSpace X]
    {ρ : X → ℝ≥0∞} (hρ : ∀ x, 0 < ρ x) {S : Set X}
    (hS : S.PairwiseDisjoint (fun x => Metric.eball x (ρ x)))
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    ρ x ≤ edist x y := by
  by_contra hlt
  push Not at hlt
  have hyx : y ∈ Metric.eball x (ρ x) := lt_of_eq_of_lt (edist_comm y x) hlt
  have hyy : y ∈ Metric.eball y (ρ y) := by
    rw [Metric.mem_eball, edist_self]
    exact hρ y
  exact (Set.disjoint_left.mp (hS hx hy hxy)) hyx hyy

theorem exists_edist_lt_add_of_maximal_disjoint_eball {X : Type*} [EMetricSpace X]
    {ρ : X → ℝ≥0∞} (hρ : ∀ x, 0 < ρ x) {S : Set X}
    (hS : S.PairwiseDisjoint (fun x => Metric.eball x (ρ x)))
    (hmax : ∀ T, S ⊆ T → T.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) → T ⊆ S)
    (z : X) :
    ∃ x ∈ S, edist z x < ρ z + ρ x := by
  by_cases hz : z ∈ S
  · refine ⟨z, hz, ?_⟩
    rw [edist_self]
    exact lt_of_lt_of_le (hρ z) (le_add_right le_rfl)
  · have hcon : ∃ x ∈ S, ¬ Disjoint (Metric.eball z (ρ z)) (Metric.eball x (ρ x)) := by
      by_contra h
      push Not at h
      exact hz (hmax (insert z S) (Set.subset_insert z S)
        (hS.insert fun y hy _ => h y hy) (Set.mem_insert z S))
    obtain ⟨x, hxS, hndis⟩ := hcon
    obtain ⟨w, hwz, hwx⟩ := Set.not_disjoint_iff.mp hndis
    refine ⟨x, hxS, ?_⟩
    calc
      edist z x ≤ edist z w + edist w x := edist_triangle _ _ _
      _ < ρ z + ρ x := by
        rw [edist_comm z w]
        exact ENNReal.add_lt_add hwz hwx

theorem exists_maximal_disjoint_eball_net {X : Type*} [EMetricSpace X]
    {ρ : X → ℝ≥0∞} (hρ : ∀ x, 0 < ρ x) :
    ∃ S : Set X,
      S.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) ∧
      (∀ T, S ⊆ T → T.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) → T ⊆ S) ∧
      (∀ z, ∃ x ∈ S, edist z x < ρ z + ρ x) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ x ≤ edist x y) := by
  classical
  have hchainub : ∀ c ⊆ {T : Set X | T.PairwiseDisjoint fun x => Metric.eball x (ρ x)},
      IsChain (· ⊆ ·) c → ∃ ub ∈ {T : Set X | T.PairwiseDisjoint fun x => Metric.eball x (ρ x)},
        ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    rw [Set.mem_sUnion] at hx hy
    obtain ⟨s₁, hs₁, hx⟩ := hx
    obtain ⟨s₂, hs₂, hy⟩ := hy
    rcases hchain.total hs₁ hs₂ with hsub | hsub
    · exact hc hs₂ (hsub hx) hy hxy
    · exact hc hs₁ hx (hsub hy) hxy
  obtain ⟨S, hS, hmax⟩ :=
    zorn_subset {T : Set X | T.PairwiseDisjoint fun x => Metric.eball x (ρ x)} hchainub
  have hmax' : ∀ T, S ⊆ T → T.PairwiseDisjoint (fun x => Metric.eball x (ρ x)) → T ⊆ S :=
    fun T hST hT => hmax hT hST
  exact ⟨S, hS, hmax',
    exists_edist_lt_add_of_maximal_disjoint_eball hρ hS hmax',
    fun x hx y hy hxy => edist_le_of_pairwiseDisjoint_eball hρ hS hx hy hxy⟩

theorem finite_and_card_le_of_packingBound {X : Type*} [MetricSpace X] (O : X)
    {ρ : X → ℝ} {A : ℝ → ℕ} (hρ : ∀ x, 0 < ρ x)
    (pack : ∀ r (J : Finset X), (∀ x ∈ J, dist x O ≤ r) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → ρ x ≤ dist x y) → J.card ≤ A r)
    {S : Set X} (hS : S.PairwiseDisjoint (fun x => Metric.ball x (ρ x))) :
    ∀ r, ({x ∈ S | dist x O ≤ r}).Finite ∧ ({x ∈ S | dist x O ≤ r}).ncard ≤ A r := by
  classical
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ x ≤ dist x y := by
    intro x hx y hy hxy
    by_contra hlt
    push Not at hlt
    have hyx : y ∈ Metric.ball x (ρ x) := by
      simpa [Metric.mem_ball, dist_comm] using hlt
    have hyy : y ∈ Metric.ball y (ρ y) := by
      rw [Metric.mem_ball, dist_self]
      exact hρ y
    exact (Set.disjoint_left.mp (hS hx hy hxy)) hyx hyy
  intro r
  let U : Set X := {x ∈ S | dist x O ≤ r}
  have hfin : U.Finite := by
    by_contra hinf
    have hinf' : U.Infinite := hinf
    obtain ⟨t, hts, htcard⟩ := hinf'.exists_subset_card_eq (A r + 1)
    have hcard := pack r t (fun x hx => (hts (Finset.mem_coe.mpr hx)).2)
      (fun x hx y hy hxy => hsep x (hts (Finset.mem_coe.mpr hx)).1
        y (hts (Finset.mem_coe.mpr hy)).1 hxy)
    have hle : A r + 1 ≤ A r := by
      rw [← htcard]
      exact hcard
    exact Nat.not_succ_le_self (A r) hle
  refine ⟨hfin, ?_⟩
  by_contra hle
  push Not at hle
  have hge : A r + 1 ≤ U.ncard := Nat.succ_le_of_lt hle
  have hge' : A r + 1 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact hge
  obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (s := hfin.toFinset) (n := A r + 1) hge'
  have hcard := pack r t (fun x hx => (hfin.mem_toFinset.mp (hts hx)).2)
    (fun x hx y hy hxy => hsep x (hfin.mem_toFinset.mp (hts hx)).1
      y (hfin.mem_toFinset.mp (hts hy)).1 hxy)
  have hle' : A r + 1 ≤ A r := by
    rw [← htcard]
    exact hcard
  exact Nat.not_succ_le_self (A r) hle'

end Metric
