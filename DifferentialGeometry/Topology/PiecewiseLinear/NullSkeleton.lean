module

public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Topology.PiecewiseLinear.OpenFaces

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

theorem volume_space_sdiff_iUnion_openFace_eq_zero (μ : Measure E) [IsAddHaarMeasure μ]
    (K : Geometry.SimplicialComplex ℝ E) (d : ℕ) (hfin : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = d + 1 ∧ s ⊆ t) :
    μ (K.space \ openFaces K d) = 0 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hsubE : Subsingleton E := hsub
    have hempty : K.space \ openFaces K d = ∅ := by
      ext x
      constructor
      · intro hx
        exfalso
        obtain ⟨s0, hs0, hxs0⟩ := K.mem_space_iff.mp hx.1
        obtain ⟨t, ht, hc, hst⟩ := hpure s0 hs0
        have ht1 : t.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a _ b _
          exact hsubE.elim a b
        have hd0 : d = 0 := by omega
        have htcard : t.card = 1 := by omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp htcard
        have hxconv : x ∈ convexHull ℝ (t : Set E) :=
          convexHull_mono (Finset.coe_subset.mpr hst) hxs0
        have hxv : x = v := by
          rw [hv] at hxconv
          simpa using hxconv
        have hxo : x ∈ openFaces K d := by
          rw [hd0]
          refine mem_iUnion₂.mpr ⟨{v}, ⟨?_, ?_⟩, ?_⟩
          · rw [← hv]
            exact ht
          · simp
          · rw [hxv]
            exact DifferentialGeometry.Topology.PiecewiseLinear.mem_openSimplex_singleton v
        exact hx.2 hxo
      · intro h
        exact absurd h (by simp)
    rw [hempty, measure_empty]
  · have hntE : Nontrivial E := hnt
    classical
      have hF : {s : Finset E | s ∈ K.faces ∧ s.card = d + 1}.Finite :=
        hfin.subset fun s hs => hs.1
      have hsub : K.space \ openFaces K d ⊆
          ⋃ s ∈ {s : Finset E | s ∈ K.faces ∧ s.card = d + 1},
            ((s : Set E) ∪ frontier (convexHull ℝ (s : Set E))) := by
        intro x hx
        obtain ⟨s0, hs0, hxs0⟩ := K.mem_space_iff.mp hx.1
        obtain ⟨t, ht, hc, hst⟩ := hpure s0 hs0
        have hxh : x ∈ convexHull ℝ (t : Set E) := convexHull_mono (Finset.coe_subset.mpr hst) hxs0
        refine mem_iUnion₂.mpr ⟨t, ⟨ht, hc⟩, ?_⟩
        by_cases hxt : x ∈ (t : Set E)
        · exact Or.inl hxt
        · refine Or.inr ?_
          rw [(t.finite_toSet.isCompact_convexHull ℝ).isClosed.frontier_eq]
          refine ⟨(t.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq ▸ subset_closure hxh, ?_⟩
          intro hint
          have hne : (interior (convexHull ℝ (t : Set E))).Nonempty := ⟨x, hint⟩
          have hspan : affineSpan ℝ (convexHull ℝ (t : Set E)) = ⊤ :=
            (convex_convexHull ℝ (t : Set E)).interior_nonempty_iff_affineSpan_eq_top.mp hne
          rw [affineSpan_convexHull] at hspan
          have hcard : t.card = Module.finrank ℝ E + 1 := by
            simpa using (K.indep ht).affineSpan_eq_top_iff_card_eq_finrank_add_one.mp
              (by simpa using hspan)
          have hopen : x ∈ DifferentialGeometry.Analysis.Convex.openSimplex t := by
            rw [← DifferentialGeometry.Topology.PiecewiseLinear.interior_convexHull_eq_openSimplex
              (K.indep ht) hcard]
            exact hint
          exact hx.2 (openSimplex_subset_openFaces ht hc hopen)
      refine measure_mono_null hsub ((measure_biUnion_null_iff hF.countable).mpr fun s _ => ?_)
      exact measure_union_null (s.finite_toSet.measure_zero μ)
        (Convex.addHaar_frontier μ (convex_convexHull ℝ (s : Set E)))


end Geometry.SimplicialComplex

section NullIntersection

set_option autoImplicit false

open Set MeasureTheory

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem card_le_finrank_add_one_of_affineIndependent [FiniteDimensional ℝ E]
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) :
    s.card ≤ Module.finrank ℝ E + 1 := by
  by_cases hne : s.Nonempty
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
    have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) = n := by
      exact hs.finrank_vectorSpan (by simpa using hn)
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) ≤
        Module.finrank ℝ E := Submodule.finrank_le _
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]

theorem volume_convexHull_inter_eq_zero [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hne : s ≠ t) :
    μ (convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E)) = 0 := by
  classical
  have hsub : convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s ∩ t : Finset E) : Set E) :=
    (Finset.coe_inter s t).symm ▸ K.inter_subset_convexHull hs ht
  have hs_card : s.card ≤ Module.finrank ℝ E + 1 :=
    card_le_finrank_add_one_of_affineIndependent (K.indep hs)
  have ht_card : t.card ≤ Module.finrank ℝ E + 1 :=
    card_le_finrank_add_one_of_affineIndependent (K.indep ht)
  have hcard : (s ∩ t).card ≤ Module.finrank ℝ E := by
    by_cases hst : s ⊆ t
    · have hlt : s.card < t.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩)
      have hEq : s ∩ t = s := Finset.inter_eq_left.mpr hst
      rw [hEq]
      omega
    · have hlt : (s ∩ t).card < s.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, ?_⟩)
        intro heq
        exact hst (by rw [← heq]; exact Finset.inter_subset_right)
      omega
  have hspan : affineSpan ℝ ((s ∩ t : Finset E) : Set E) ≠ ⊤ := by
    intro htop
    have hindep : AffineIndependent ℝ ((↑) : (s ∩ t : Finset E) → E) :=
      (K.indep hs).mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    have hr : Set.range ((↑) : (s ∩ t : Finset E) → E) =
        ((s ∩ t : Finset E) : Set E) := by
      ext x
      simp
    rw [← hr] at htop
    have hc := hindep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop
    rw [Fintype.card_coe] at hc
    omega
  exact measure_mono_null (hsub.trans (convexHull_subset_affineSpan _))
    (Measure.addHaar_affineSubspace (E := E) μ _ hspan)

end Geometry.SimplicialComplex

end NullIntersection
