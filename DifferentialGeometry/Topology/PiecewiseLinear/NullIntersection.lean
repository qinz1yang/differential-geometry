module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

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
