module

public import DifferentialGeometry.Analysis.Convex.Centroid
public import DifferentialGeometry.Topology.Homology.SimplicialChain

public section

open Finset

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_max (r : LinearOrder E) {t : Finset E} {m : E}
    (hm : ∀ x ∈ t, r.lt x m) :
    Homology.incidenceIndex r (insert m t) m = t.card := by
  let _ := r
  classical
  have h : (insert m t).filter (fun w => w < m) = t := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw | hw, hlt⟩
      · exact absurd (hw ▸ hlt) (lt_irrefl m)
      · exact hw
    · exact fun hw => ⟨Or.inr hw, hm w hw⟩
  change ((insert m t).filter (fun w => w < m)).card = t.card
  rw [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_insert_of_lt (r : LinearOrder E) {t : Finset E} {m v : E}
    (hm : ∀ x ∈ t, r.lt x m) (hv : v ∈ t) :
    Homology.incidenceIndex r (insert m t) v = Homology.incidenceIndex r t v := by
  let _ := r
  classical
  have h : (insert m t).filter (fun w => w < v) = t.filter (fun w => w < v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hw | hw, hlt⟩
      · exact absurd (lt_trans (hw ▸ hlt) (hm v hv)) (lt_irrefl m)
      · exact ⟨hw, hlt⟩
    · rintro ⟨hw, hlt⟩
      exact ⟨Or.inr hw, hlt⟩
  change ((insert m t).filter (fun w => w < v)).card = (t.filter (fun w => w < v)).card
  rw [h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem prod_incidenceSign (r : LinearOrder E) (s : Finset E) :
    ∏ v ∈ s, Homology.incidenceSign r s v = (-1 : ℤ) ^ s.card.choose 2 := by
  let _ := r
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m t hm ih =>
      have hmt : m ∉ t := fun h => lt_irrefl m (hm m h)
      rw [Finset.prod_insert hmt, Homology.incidenceSign, incidenceIndex_max r hm]
      have hrest : ∏ v ∈ t, Homology.incidenceSign r (insert m t) v = ∏ v ∈ t, Homology.incidenceSign r t v :=
        Finset.prod_congr rfl fun v hv => by
          rw [Homology.incidenceSign, Homology.incidenceSign, incidenceIndex_insert_of_lt r hm hv]
      rw [hrest, ih, Finset.card_insert_of_notMem hmt, ← pow_add, Nat.choose_succ_succ,
        Nat.choose_one_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem prod_incidenceSign_triple (r : LinearOrder E) {a b c : E} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Homology.incidenceSign r ({a, b, c} : Finset E) a * Homology.incidenceSign r ({a, b, c} : Finset E) b *
        Homology.incidenceSign r ({a, b, c} : Finset E) c = -1 := by
  let _ := r
  classical
  have hcard : ({a, b, c} : Finset E).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hprod := prod_incidenceSign r ({a, b, c} : Finset E)
  rw [hcard] at hprod
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton] at hprod
  rw [mul_assoc, hprod]
  norm_num

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum_incidenceIndex (r : LinearOrder E) (s : Finset E) :
    ∑ v ∈ s, Homology.incidenceIndex r s v = s.card.choose 2 := by
  let _ := r
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m t hm ih =>
      have hmt : m ∉ t := fun h => lt_irrefl m (hm m h)
      rw [Finset.sum_insert hmt, incidenceIndex_max r hm]
      have hrest : ∑ v ∈ t, Homology.incidenceIndex r (insert m t) v = ∑ v ∈ t, Homology.incidenceIndex r t v :=
        Finset.sum_congr rfl fun v hv => incidenceIndex_insert_of_lt r hm hv
      rw [hrest, ih, Finset.card_insert_of_notMem hmt, Nat.choose_succ_succ, Nat.choose_one_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_union [DecidableEq E] (r : LinearOrder E) {s t : Finset E}
    (h : Disjoint s t) (v : E) :
    Homology.incidenceIndex r (s ∪ t) v = Homology.incidenceIndex r s v + Homology.incidenceIndex r t v := by
  simp only [Homology.incidenceIndex]
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem incidenceIndex_singleton_self (r : LinearOrder E) (v : E) :
    Homology.incidenceIndex r {v} v = 0 := by
  have h := sum_incidenceIndex r ({v} : Finset E)
  rw [Finset.sum_singleton, Finset.card_singleton] at h
  simpa using h

end DifferentialGeometry.Topology.PiecewiseLinear
