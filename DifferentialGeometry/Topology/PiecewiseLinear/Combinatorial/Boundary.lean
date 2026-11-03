module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_boundary_cofaces
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K) {e : Finset E}
    (he : e ∈ (boundaryComplex n K).faces) (hcard : e.card = n - 1) :
    ∃ s₁ s₂ : Finset E, s₁ ≠ s₂ ∧ s₁ ∈ (boundaryComplex n K).faces ∧
      s₂ ∈ (boundaryComplex n K).faces ∧ e ⊂ s₁ ∧ e ⊂ s₂ ∧
      ∀ s ∈ (boundaryComplex n K).faces, e ⊂ s → s = s₁ ∨ s = s₂ := by
  cases n with
  | zero =>
    have hne := (boundaryComplex 0 K).nonempty_of_mem_faces he
    have hempty : e = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    exact (Finset.not_nonempty_empty (hempty ▸ hne)).elim
  | succ n =>
    cases n with
    | zero =>
      have hne := (boundaryComplex 1 K).nonempty_of_mem_faces he
      have hpos := Finset.card_pos.mpr hne
      omega
    | succ m =>
      let _ : Finite (boundaryComplex (m + 2) K).faces :=
        (boundaryComplex_faces_finite (m + 2) K).to_subtype
      have hB : IsCombinatorialManifold (m + 1) (boundaryComplex (m + 2) K) :=
        isCombinatorialManifold_boundaryComplex K hK
      have hecard : e.card = m + 1 := by omega
      obtain ⟨a, b, hab, hset⟩ :=
        hB.codimension_one_cofaces (boundaryComplex (m + 2) K) he hecard
      have ha : a ∉ e ∧ insert a e ∈ (boundaryComplex (m + 2) K).faces := by
        have h : a ∈ {w | w ∉ e ∧ insert w e ∈ (boundaryComplex (m + 2) K).faces} := by
          rw [hset]
          exact mem_insert a {b}
        exact h
      have hb : b ∉ e ∧ insert b e ∈ (boundaryComplex (m + 2) K).faces := by
        have h : b ∈ {w | w ∉ e ∧ insert w e ∈ (boundaryComplex (m + 2) K).faces} := by
          rw [hset]
          exact mem_insert_of_mem a (mem_singleton b)
        exact h
      refine ⟨insert a e, insert b e, ?_, ha.2, hb.2, Finset.ssubset_insert ha.1,
        Finset.ssubset_insert hb.1, ?_⟩
      · intro h
        have hmem : a ∈ insert b e := by
          rw [← h]
          exact Finset.mem_insert_self a e
        exact hab ((Finset.mem_insert.mp hmem).resolve_right ha.1)
      · intro s hs hsub
        have hmem := (hK.mem_boundaryComplex_faces_iff (n := m + 1) K).mp hs
        have hle : s.card ≤ m + 2 := hmem.2.1
        have hge : m + 2 ≤ s.card := by
          have := Finset.card_lt_card hsub
          omega
        have hscard : s.card = m + 2 := le_antisymm hle hge
        obtain ⟨x, hx, hxs⟩ := Finset.exists_eq_insert_iff.mpr
          ⟨hsub.subset, by rw [hscard, hecard]⟩
        have hxset : x ∈ {w | w ∉ e ∧ insert w e ∈ (boundaryComplex (m + 2) K).faces} := by
          refine ⟨hx, ?_⟩
          rw [hxs]
          exact hs
        rw [hset] at hxset
        rcases hxset with rfl | rfl
        · exact Or.inl hxs.symm
        · exact Or.inr hxs.symm

end DifferentialGeometry.Topology.PiecewiseLinear
