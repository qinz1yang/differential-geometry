module

public import Mathlib.Topology.Closure
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Maps.Proper.Basic
public import DifferentialGeometry.Topology.Combinatorics.BranchUpdates
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Monotone

@[expose] public section

namespace DifferentialGeometry.Topology

open Set

theorem frontier_union_eq_sdiff_closure_of_frontier_subset_interior
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hB : frontier B ⊆ interior A) :
    frontier (A ∪ B) = frontier A \ closure B := by
  apply Subset.antisymm
  · intro x hx
    have hxA : x ∈ frontier A := by
      rcases frontier_union_subset A B hx with hA | hB'
      · exact hA.1
      · exact False.elim (hx.2 (interior_mono subset_union_left (hB hB'.2)))
    refine ⟨hxA, ?_⟩
    intro hxB
    apply hxA.2 (hB ⟨hxB, ?_⟩)
    intro hxBi
    exact hx.2 (interior_mono subset_union_right hxBi)
  · rintro x ⟨hxA, hxB⟩
    refine ⟨closure_mono subset_union_left hxA.1, ?_⟩
    intro hx
    apply hxA.2
    apply mem_interior.mpr
    refine ⟨interior (A ∪ B) ∩ (closure B)ᶜ, ?_,
      isOpen_interior.inter isClosed_closure.isOpen_compl, hx, hxB⟩
    intro y hy
    exact (interior_subset hy.1).resolve_right (fun h ↦ hy.2 (subset_closure h))

theorem frontier_union_eq_sdiff_of_isClosed_of_frontier_subset_interior
    {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hclosed : IsClosed B) (hB : frontier B ⊆ interior A) :
    frontier (A ∪ B) = frontier A \ B := by
  rw [frontier_union_eq_sdiff_closure_of_frontier_subset_interior hB, hclosed.closure_eq]

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

theorem isOpen_iUnion_of_recurrent_frontier_updates
    {M ι : Type*} [TopologicalSpace M]
    (W : ℕ → Set M) (face : ℕ → ι → Set M) (label : ℕ → ι)
    (hfrontier : ∀ n, frontier (W n) ⊆ ⋃ i, face n i)
    (hunchanged : ∀ n i, label n ≠ i → face (n + 1) i = face n i)
    (hfilled : ∀ n, face n (label n) ⊆ interior (W (n + 1)))
    (hrecurrent : ∀ i N, ∃ n, N ≤ n ∧ label n = i) :
    IsOpen (⋃ n, W n) := by
  classical
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
  have hxi : ∃ k, x ∈ interior (W k) := by
    by_cases hint : x ∈ interior (W n)
    · exact ⟨n, hint⟩
    have hxf : x ∈ frontier (W n) := (mem_frontier_iff_notMem_interior hxn).mpr hint
    obtain ⟨i, hface⟩ := Set.mem_iUnion.mp (hfrontier n hxf)
    have hex : ∃ k, n ≤ k ∧ label k = i := hrecurrent i n
    have hk := Nat.find_spec hex
    have heq : face (Nat.find hex) i = face n i :=
      eq_of_no_update_between label face hunchanged i hk.1 (by
        intro m hnm hmk hm
        exact Nat.find_min hex hmk ⟨hnm, hm⟩)
    refine ⟨Nat.find hex + 1, hfilled _ ?_⟩
    rw [hk.2, heq]
    exact hface
  obtain ⟨k, hk⟩ := hxi
  exact ⟨interior (W k), interior_subset.trans (Set.subset_iUnion W k), isOpen_interior, hk⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

open Set

theorem closure_interior_eq_of_frontier_subset_closure_interior
    {M : Type*} [TopologicalSpace M] {D : Set M} (hD : IsClosed D)
    (hfront : frontier D ⊆ closure (interior D)) : closure (interior D) = D := by
  apply Subset.antisymm hD.closure_interior_subset
  intro x hx
  by_cases hi : x ∈ interior D
  · exact subset_closure hi
  · exact hfront ((mem_frontier_iff_notMem_interior hx).mpr hi)

theorem eq_univ_of_recurrent_frontier_attachments
    {X Y ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [Finite ι]
    (R B : ℕ → Set X) (hclosed : IsClosed (R 0)) (hne : (R 0).Nonempty)
    (hstep : ∀ n, R (n + 1) = R n ∪ B n)
    (face : ℕ → ι → Set X) (label : ℕ → ι)
    (hfrontier : ∀ n, frontier (R n) ⊆ ⋃ i, face n i)
    (hunchanged : ∀ n i, label n ≠ i → face (n + 1) i = face n i)
    (hfilled : ∀ n, face n (label n) ⊆ interior (R (n + 1)))
    (hrecurrent : ∀ i N, ∃ n, N ≤ n ∧ label n = i)
    (ends : ι → Y → X) (hclosedRanges : ∀ i, IsClosed (range (ends i)))
    (hrange : ∀ i, range (ends i) = ⋃ n, ⋃ (_ : label n = i), B n) :
    (⋃ n, R n) = univ ∧ R 0 ∪ ⋃ i, range (ends i) = univ := by
  have hdecomposition : (⋃ n, R n) = R 0 ∪ ⋃ i, range (ends i) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro n
      induction n with
      | zero => exact subset_union_left
      | succ n ih =>
        rw [hstep n]
        refine union_subset ih ?_
        intro x hx
        right
        apply mem_iUnion.mpr
        refine ⟨label n, ?_⟩
        rw [hrange]
        exact mem_iUnion₂.mpr ⟨n, rfl, hx⟩
    · refine union_subset (subset_iUnion R 0) ?_
      apply iUnion_subset
      intro i
      rw [hrange]
      apply iUnion_subset
      intro n
      apply iUnion_subset
      intro hn
      have hsub : B n ⊆ R (n + 1) := (hstep n).symm ▸ subset_union_right
      exact hsub.trans (subset_iUnion R (n + 1))
  have hopen : IsOpen (⋃ n, R n) :=
    isOpen_iUnion_of_recurrent_frontier_updates R face label hfrontier hunchanged hfilled hrecurrent
  have hclosedall : IsClosed (⋃ n, R n) := by
    rw [hdecomposition]
    exact hclosed.union (isClosed_iUnion_of_finite hclosedRanges)
  have hfull : (⋃ n, R n) = univ :=
    (show IsClopen (⋃ n, R n) from ⟨hclosedall, hopen⟩).eq_univ
      (hne.mono (subset_iUnion R 0))
  exact ⟨hfull, hdecomposition.symm.trans hfull⟩

theorem eq_univ_of_recurrent_frontier_attachments_of_proper
    {X Y ι : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace Y] [Finite ι]
    (R B : ℕ → Set X) (hclosed : IsClosed (R 0)) (hne : (R 0).Nonempty)
    (hstep : ∀ n, R (n + 1) = R n ∪ B n)
    (face : ℕ → ι → Set X) (label : ℕ → ι)
    (hfrontier : ∀ n, frontier (R n) ⊆ ⋃ i, face n i)
    (hunchanged : ∀ n i, label n ≠ i → face (n + 1) i = face n i)
    (hfilled : ∀ n, face n (label n) ⊆ interior (R (n + 1)))
    (hrecurrent : ∀ i N, ∃ n, N ≤ n ∧ label n = i)
    (ends : ι → Y → X) (hproper : ∀ i, IsProperMap (ends i))
    (hrange : ∀ i, range (ends i) = ⋃ n, ⋃ (_ : label n = i), B n) :
    (⋃ n, R n) = univ ∧ R 0 ∪ ⋃ i, range (ends i) = univ  := by
  exact eq_univ_of_recurrent_frontier_attachments R B hclosed hne hstep face label
    hfrontier hunchanged hfilled hrecurrent ends (fun i => (hproper i).isClosed_range) hrange

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

open Set Filter

theorem image_interior_of_bijOn_frontier
    {X : Type*} [TopologicalSpace X] {K₁ K₂ : Set X} (hK₂ : IsClosed K₂)
    {B : X → X} (hBK : BijOn B K₂ K₁)
    (hBfr : BijOn B (frontier K₂) (frontier K₁)) :
    B '' interior K₂ = interior K₁ := by
  rw [← self_sdiff_frontier K₂, ← self_sdiff_frontier K₁]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxf⟩, rfl⟩
    refine ⟨hBK.mapsTo hx, fun hyf => hxf ?_⟩
    obtain ⟨x', hx', hxx'⟩ := hBfr.surjOn hyf
    have hx'K : x' ∈ K₂ := hK₂.frontier_subset hx'
    rwa [hBK.injOn hx'K hx hxx'] at hx'
  · rintro ⟨hy, hyf⟩
    obtain ⟨x, hx, rfl⟩ := hBK.surjOn hy
    exact ⟨x, ⟨hx, fun hxf => hyf (hBfr.mapsTo hxf)⟩, rfl⟩

theorem exists_mem_frontier_of_eventually_notMem
    {X : Type*} [TopologicalSpace X] {Z : Set X} (hZ : IsClosed Z)
    {q : ℝ → X} (hq : Continuous q) {s : ℝ} (hs : q s ∈ Z)
    (hexit : ∀ᶠ t : ℝ in atTop, q t ∉ Z) :
    ∃ t : ℝ, s ≤ t ∧ q t ∈ frontier Z := by
  let A : Set ℝ := q ⁻¹' Z ∩ Ici s
  have hA : IsClosed A := (hZ.preimage hq).inter isClosed_Ici
  have hAne : A.Nonempty := ⟨s, hs, by simp⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp hexit
  have hAb : BddAbove A := ⟨T, fun t ht => le_of_not_ge fun h => hT t h ht.1⟩
  let t := sSup A
  have htA : t ∈ A := hA.csSup_mem hAne hAb
  refine ⟨t, htA.2, subset_closure htA.1, ?_⟩
  intro hint
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp
    (hq.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
  have htd : t + d / 2 ∈ Metric.ball t d := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hd)]
    linarith
  have hqt : q (t + d / 2) ∈ Z := interior_subset (hball htd)
  have hst : s ≤ t := htA.2
  have hm : t + d / 2 ∈ A := ⟨hqt, by change s ≤ t + d / 2; linarith⟩
  have hle : t + d / 2 ≤ t := le_csSup hAb hm
  linarith

theorem inter_frontier_eq_of_frontier_union_eq
    {X : Type*} [TopologicalSpace X] {D S T₁ T₂ A : Set X} {a b : X}
    (hS : IsClosed S) (hSD : S ⊆ D) (hfr : frontier S = T₁ ∪ A ∪ T₂)
    (hT₁ : T₁ ∩ frontier D = {a}) (hT₂ : T₂ ∩ frontier D = {b})
    (ha : a ∈ A) (hb : b ∈ A) (hAD : A ⊆ frontier D) :
    S ∩ frontier D = A := by
  refine Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have hxfr : x ∈ frontier S :=
      ⟨subset_closure hx.1, fun h => hx.2.2 (interior_mono hSD h)⟩
    rw [hfr] at hxfr
    rcases hxfr with h | h
    · rcases h with h | h
      · have hxa : x = a := hT₁.subset ⟨h, hx.2⟩
        rw [hxa]
        exact ha
      · exact h
    · have hxb : x = b := hT₂.subset ⟨h, hx.2⟩
      rw [hxb]
      exact hb
  · exact ⟨hS.frontier_subset (by rw [hfr]; exact Or.inl (Or.inr hx)), hAD hx⟩

theorem inter_subset_frontier_of_subset_of_disjoint_interior
    {X : Type*} [TopologicalSpace X] {A B N : Set X} (hA : A ⊆ N)
    (hB : Disjoint B (interior N)) : A ∩ B ⊆ frontier A := by
  intro x hx
  exact ⟨subset_closure hx.1, fun hxi =>
    Set.disjoint_left.mp hB hx.2 (interior_mono hA hxi)⟩

theorem frontier_sdiff_interior_of_subset_interior
    {X : Type*} [TopologicalSpace X] {W X' : Set X} (hW : IsClosed W)
    (hX : IsClosed X') (hXreg : closure (interior X') = X')
    (hXW : X' ⊆ interior W) :
    frontier (W \ interior X') = frontier W ∪ frontier X' := by
  have hc : IsClosed (W \ interior X') := hW.sdiff isOpen_interior
  have hint : interior (W \ interior X') = interior W \ X' := by
    rw [sdiff_eq, interior_inter, interior_compl, hXreg, ← sdiff_eq]
  rw [hc.frontier_eq, hint, hW.frontier_eq, hX.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨hxW, hxi⟩, hx⟩
    by_cases hxW' : x ∈ interior W
    · right
      have hxX : x ∈ X' := by
        by_contra hxX
        exact hx ⟨hxW', hxX⟩
      exact ⟨hxX, hxi⟩
    · exact Or.inl ⟨hxW, hxW'⟩
  · rintro (⟨hxW, hxW'⟩ | ⟨hxX, hxi⟩)
    · refine ⟨⟨hxW, fun h => hxW' (hXW (interior_subset h))⟩, fun h => hxW' h.1⟩
    · exact ⟨⟨interior_subset (hXW hxX), hxi⟩, fun h => h.2 hxX⟩

end DifferentialGeometry.Topology
