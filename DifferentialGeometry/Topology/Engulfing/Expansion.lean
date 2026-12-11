module

public import DifferentialGeometry.Topology.Engulfing.EngulfingSequence
public import DifferentialGeometry.Topology.SimplicialComplex.Expansion.ElementaryCollapse
public import DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.SubcomplexSpaces

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Geometry _root_.Topology
open scoped ContinuousMap

noncomputable section

variable {E M : Type*} [DecidableEq E] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace M]

omit [FiniteDimensional ℝ E] in
private theorem finiteSimplexExpansionIn_isCompact {K : SimplicialComplex ℝ E} {A C : Set E}
    (h : DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K A C) (hA : IsCompact A) : IsCompact C := by
  induction h with
  | refl => exact hA
  | @snoc C V B h hV ha ih => exact ih.union (V.finite_toSet.isCompact_convexHull ℝ)

omit [FiniteDimensional ℝ E] in
private theorem simplexRoof_subset_skeleton (K : SimplicialComplex ℝ E) {V B : Finset E} {q : ℕ}
    (hV : V ∈ K.faces) (hB : B ⊆ V) (hcard : V.card ≤ q + 2) :
    DifferentialGeometry.Topology.SimplicialComplex.Expansion.simplexRoof V B ⊆ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
  have hne : (V.erase i).Nonempty := Finset.coe_nonempty.mp
    (convexHull_nonempty_iff.mp ⟨x, hxi⟩)
  have hiV := hB hi
  apply (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).convexHull_subset_space
    ⟨K.down_closed hV (Finset.erase_subset _ _) hne, ?_⟩ hxi
  rw [Finset.card_erase_of_mem hiV]
  omega

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem skeleton_space_mono (K : SimplicialComplex ℝ E) {q p : ℕ} (hqp : q ≤ p) :
    (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space ⊆ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).space := by
  classical
  intro x hx
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
  exact (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).convexHull_subset_space
    ⟨ht.1, ht.2.trans (Nat.add_le_add_right hqp 1)⟩ hxt

private def skeletalCoveredCore (K : SimplicialComplex ℝ E) (A C : Set E) (q : ℕ) : Set E :=
  A ∪ (C ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space)

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem skeletalCoveredCore_self (K : SimplicialComplex ℝ E) (A : Set E) (q : ℕ) :
    skeletalCoveredCore K A A q = A := by
  classical
  exact union_eq_left.mpr inter_subset_left

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem skeletalCoveredCore_subset {K : SimplicialComplex ℝ E} {A C : Set E} {q : ℕ}
    (hAC : A ⊆ C) : skeletalCoveredCore K A C q ⊆ C := by
  classical
  exact union_subset hAC inter_subset_left

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem skeletalCoveredCore_union (K : SimplicialComplex ℝ E) (A C S : Set E) (q : ℕ) :
    skeletalCoveredCore K A (C ∪ S) q =
      skeletalCoveredCore K A C q ∪ (S ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space) := by
  classical
  ext x
  simp only [skeletalCoveredCore, mem_union, mem_inter_iff]
  tauto

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem skeletalCoveredCore_union_of_subset (K : SimplicialComplex ℝ E)
    (A C S : Set E) (q : ℕ) (hSA : S ⊆ A) :
    skeletalCoveredCore K A (C ∪ S) q = skeletalCoveredCore K A C q := by
  classical
  rw [skeletalCoveredCore_union]
  exact union_eq_left.mpr (inter_subset_left.trans (hSA.trans subset_union_left))

omit [DecidableEq E] [FiniteDimensional ℝ E] in
private theorem skeletalCoveredCore_isCompact {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {A C : Set E} (hA : IsCompact A) (hC : IsCompact C) (q : ℕ) :
    IsCompact (skeletalCoveredCore K A C q) := by
  classical
  have hsk : (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).faces.Finite := hK.subset (fun _ hs => hs.1)
  exact hA.union (hC.inter_right
    (hsk.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed)

omit [FiniteDimensional ℝ E] in
private theorem simplexAttachment_skeletalCoveredCore {K : SimplicialComplex ℝ E}
    {A C : Set E} {V B : Finset E} {q : ℕ}
    (h : DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachment C V B) (hV : V ∈ K.faces)
    (hAC : A ⊆ C) (hcard : V.card ≤ q + 2) :
    DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachment (skeletalCoveredCore K A C q) V B := by
  refine ⟨h.independent, h.properRoof, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hx, hxV⟩
    exact h.intersection ▸ ⟨skeletalCoveredCore_subset hAC hx, hxV⟩
  · intro x hx
    have hroof := h.intersection.symm ▸ hx
    exact ⟨Or.inr ⟨hroof.1, simplexRoof_subset_skeleton K hV h.properRoof.subset hcard hx⟩,
      hroof.2⟩

omit [FiniteDimensional ℝ E] in
private theorem finiteSimplexExpansionIn_isSubcomplexSpace {K : SimplicialComplex ℝ E}
    {A C : Set E} (h : DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K A C) (hA : DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.isSubcomplexSpace K A) :
    DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.isSubcomplexSpace K C := by
  induction h with
  | refl => exact hA
  | snoc _ hV _ ih => exact ih.union (.face hV)

omit [FiniteDimensional ℝ E] in
theorem exists_map_engulfing_of_finite_simplex_expansion
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (f : C(K.space, M))
    (X U : Set M) (Good : C(K.space, M) → Prop) (hfGood : Good f)
    {p q : ℕ} (hqp : q ≤ p) {A C Region : Set E}
    (hstep : ∀ (B : Set E) (V W : Finset E), IsCompact B → DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.isSubcomplexSpace K B →
      A ⊆ B → B ⊆ K.space → B ⊆ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).space → V ∈ K.faces →
      V.card ≤ q + 2 → DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachment B V W →
      B ∪ convexHull ℝ (V : Set E) ⊆ Region → ∀ (g : C(K.space, M)) (H : M ≃ₜ M),
        Good g → X ∪ g '' (Subtype.val ⁻¹' B) ⊆ H '' U →
        ∀ ε : ℝ, 0 < ε → ∃ (g' : C(K.space, M)) (G : M ≃ₜ M),
          Good g' ∧ (∀ x : K.space, x.1 ∈ L.space → g' x = g x) ∧
          (∀ x, dist (g' x) (g x) < ε) ∧
          X ∪ g' '' (Subtype.val ⁻¹' (B ∪
            (convexHull ℝ (V : Set E) ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space))) ⊆ G '' (H '' U) ∧
          IsCompact (closure {x | G x ≠ x}))
    (hexp : DifferentialGeometry.Topology.SimplicialComplex.Expansion.FiniteSimplexExpansionIn K A C) (hA : IsCompact A)
    (hApoly : DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.isSubcomplexSpace K A) (hC : C ⊆ K.space) (hRegion : C ⊆ Region)
    (hAdim : A ⊆ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).space)
    (hbound : ∀ V ∈ K.faces, convexHull ℝ (V : Set E) ⊆ C →
      convexHull ℝ (V : Set E) ⊆ A ∨ V.card ≤ q + 2)
    (hstart : X ∪ f '' (Subtype.val ⁻¹' A) ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : C(K.space, M)) (H : M ≃ₜ M), Good g ∧
      (∀ x : K.space, x.1 ∈ L.space → g x = f x) ∧
      (∀ x, dist (g x) (f x) < ε) ∧
      X ∪ g '' (Subtype.val ⁻¹' (A ∪ (C ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space))) ⊆ H '' U ∧
      IsCompact (closure {x | H x ≠ x}) := by
  change ∃ (g : C(K.space, M)) (H : M ≃ₜ M), Good g ∧
    (∀ x : K.space, x.1 ∈ L.space → g x = f x) ∧
    (∀ x, dist (g x) (f x) < ε) ∧
    X ∪ g '' (Subtype.val ⁻¹' skeletalCoveredCore K A C q) ⊆ H '' U ∧
    IsCompact (closure {x | H x ≠ x})
  induction hexp generalizing ε with
  | refl =>
    refine ⟨f, Homeomorph.refl M, hfGood, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro x
      simpa only [dist_self] using hε
    · rw [skeletalCoveredCore_self]
      exact fun x hx => ⟨x, hstart hx, rfl⟩
    · simp
  | @snoc C V B h hV ha ih =>
    have hCK : C ⊆ K.space := subset_union_left.trans hC
    have hRegion₀ : C ⊆ Region := subset_union_left.trans hRegion
    have hbound₀ : ∀ W ∈ K.faces, convexHull ℝ (W : Set E) ⊆ C →
        convexHull ℝ (W : Set E) ⊆ A ∨ W.card ≤ q + 2 :=
      fun W hW hWC => hbound W hW (hWC.trans subset_union_left)
    rcases hbound V hV subset_union_right with hVA | hcard
    · obtain ⟨g, H, hgGood, hgfix, hgnear, hgcover, hcompact⟩ :=
        ih hCK hRegion₀ hbound₀ hε
      refine ⟨g, H, hgGood, hgfix, hgnear, ?_, hcompact⟩
      rwa [skeletalCoveredCore_union_of_subset K A C _ q hVA]
    · obtain ⟨g, H, hgGood, hgfix, hgnear, hgcover, hHcompact⟩ :=
        ih hCK hRegion₀ hbound₀ (half_pos hε)
      have hsmall : skeletalCoveredCore K A C q ⊆ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K p).space :=
        union_subset hAdim (inter_subset_right.trans (skeleton_space_mono K hqp))
      obtain ⟨g', G, hg'Good, hg'fix, hg'near, hg'cover, hGcompact⟩ :=
        hstep (skeletalCoveredCore K A C q) V B
          (skeletalCoveredCore_isCompact hK hA (finiteSimplexExpansionIn_isCompact h hA) q)
          (hApoly.union ((finiteSimplexExpansionIn_isSubcomplexSpace h hApoly).inter (.skeleton K q))) subset_union_left
          ((skeletalCoveredCore_subset h.subset).trans hCK) hsmall hV hcard
          (simplexAttachment_skeletalCoveredCore ha hV h.subset hcard)
          ((union_subset_union (skeletalCoveredCore_subset h.subset) subset_rfl).trans hRegion)
          g H hgGood hgcover (ε / 2) (half_pos hε)
      refine ⟨g', H.trans G, hg'Good, fun x hx => (hg'fix x hx).trans (hgfix x hx),
        ?_, ?_, isCompact_closure_moved_trans H G hHcompact hGcompact⟩
      · intro x
        calc
          dist (g' x) (f x) ≤ dist (g' x) (g x) + dist (g x) (f x) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (hg'near x) (hgnear x)
          _ = ε := add_halves ε
      · intro x hx
        have hx' : x ∈ X ∪ g' '' (Subtype.val ⁻¹' (skeletalCoveredCore K A C q ∪
            (convexHull ℝ (V : Set E) ∩ (DifferentialGeometry.Topology.SimplicialComplex.Weights.skeleton K q).space))) := by
          rcases hx with hx | ⟨z, hz, rfl⟩
          · exact Or.inl hx
          · refine Or.inr ⟨z, ?_, rfl⟩
            rw [skeletalCoveredCore_union] at hz
            exact hz
        obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := hg'cover hx'
        exact ⟨z, hz, hy⟩

end

end DifferentialGeometry.Topology.Engulfing
