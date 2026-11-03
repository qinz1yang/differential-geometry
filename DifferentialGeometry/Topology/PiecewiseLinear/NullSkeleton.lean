module

public import Mathlib.Analysis.Convex.Measure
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
          have hopen : x ∈ DifferentialGeometry.Topology.PiecewiseLinear.openSimplex t := by
            rw [← DifferentialGeometry.Topology.PiecewiseLinear.interior_convexHull_eq_openSimplex
              (K.indep ht) hcard]
            exact hint
          exact hx.2 (openSimplex_subset_openFaces ht hc hopen)
      refine measure_mono_null hsub ((measure_biUnion_null_iff hF.countable).mpr fun s _ => ?_)
      exact measure_union_null (s.finite_toSet.measure_zero μ)
        (Convex.addHaar_frontier μ (convex_convexHull ℝ (s : Set E)))


end Geometry.SimplicialComplex
