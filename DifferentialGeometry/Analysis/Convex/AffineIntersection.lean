module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open Set

theorem card_add_finrank_sup_le_of_subset_convexHull_inter {E : Type*} [AddCommGroup E]
    [Module ℝ E] [FiniteDimensional ℝ E] {s t u : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (ht : AffineIndependent ℝ ((↑) : t → E))
    (hu : AffineIndependent ℝ ((↑) : u → E)) (hune : u.Nonempty) (a : E)
    (hsub : (u : Set E) ⊆ (fun x => x + a) '' convexHull ℝ (s : Set E) ∩
      convexHull ℝ (t : Set E)) :
    u.card + Module.finrank ℝ
        (vectorSpan ℝ (s : Set E) ⊔ vectorSpan ℝ (t : Set E) : Submodule ℝ E) + 1 ≤
      s.card + t.card := by
  have hspan : vectorSpan ℝ (u : Set E) ≤
      vectorSpan ℝ (s : Set E) ⊓ vectorSpan ℝ (t : Set E) := by
    rw [vectorSpan_def, Submodule.span_le]
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_vsub.mp hz
    obtain ⟨⟨x', hx', hxx'⟩, hxt⟩ := hsub hx
    obtain ⟨⟨y', hy', hyy'⟩, hyt⟩ := hsub hy
    constructor
    · have hmem := AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hx') (convexHull_subset_affineSpan _ hy')
      rw [direction_affineSpan] at hmem
      change x - y ∈ vectorSpan ℝ (s : Set E)
      rw [← hxx', ← hyy']
      simpa only [vsub_eq_sub, add_sub_add_right_eq_sub] using hmem
    · change x -ᵥ y ∈ vectorSpan ℝ (t : Set E)
      simpa only [direction_affineSpan] using AffineSubspace.vsub_mem_direction
        (convexHull_subset_affineSpan _ hxt) (convexHull_subset_affineSpan _ hyt)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (vectorSpan ℝ (s : Set E)) (vectorSpan ℝ (t : Set E))
  have hmono := Submodule.finrank_mono hspan
  obtain ⟨u0, hu0⟩ := hune
  have hsne : s.Nonempty := by
    obtain ⟨x, hx, -⟩ := (hsub hu0).1
    exact convexHull_nonempty_iff.mp ⟨x, hx⟩
  have htne : t.Nonempty := convexHull_nonempty_iff.mp ⟨u0, (hsub hu0).2⟩
  obtain ⟨sv, hsv⟩ := hsne
  obtain ⟨tv, htv⟩ := htne
  have : Nonempty s := ⟨⟨sv, hsv⟩⟩
  have : Nonempty t := ⟨⟨tv, htv⟩⟩
  have : Nonempty u := ⟨⟨u0, hu0⟩⟩
  have hrange : ∀ v : Finset E, Set.range ((↑) : v → E) = (v : Set E) := by
    intro v
    ext x
    simp
  have hscard : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) + 1 = s.card := by
    have h := hs.finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → E))) + 1 = Fintype.card s at h
    rw [hrange s] at h
    simpa only [Fintype.card_coe] using h
  have htcard : Module.finrank ℝ (vectorSpan ℝ (t : Set E)) + 1 = t.card := by
    have h := ht.finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 = Fintype.card t at h
    rw [hrange t] at h
    simpa only [Fintype.card_coe] using h
  have hucard : Module.finrank ℝ (vectorSpan ℝ (u : Set E)) + 1 = u.card := by
    have h := hu.finrank_vectorSpan_add_one
    change Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : u → E))) + 1 = Fintype.card u at h
    rw [hrange u] at h
    simpa only [Fintype.card_coe] using h
  omega

end DifferentialGeometry.Analysis.Convex
