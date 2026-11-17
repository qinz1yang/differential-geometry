module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped unitInterval

namespace DifferentialGeometry.Topology

theorem subsingleton_pathHomotopicQuotient_of_subset_real {U : Set ℝ} (x y : U) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      rw [Path.Homotopic.Quotient.eq]
      let C : Set ℝ := Subtype.val '' (range p ∪ range q)
      have hrange : IsPreconnected (range p ∪ range q) :=
        (isPreconnected_range p.continuous).union x
          ⟨0, p.source⟩ ⟨0, q.source⟩ (isPreconnected_range q.continuous)
      have hCpre : IsPreconnected C :=
        hrange.image Subtype.val continuous_subtype_val.continuousOn
      have hCconv : Convex ℝ C := hCpre.ordConnected.convex
      have hCsub : C ⊆ U := by
        rintro z ⟨w, hw, rfl⟩
        exact w.property
      have hpC (t : unitInterval) : (p t : ℝ) ∈ C :=
        ⟨p t, Or.inl ⟨t, rfl⟩, rfl⟩
      have hqC (t : unitInterval) : (q t : ℝ) ∈ C :=
        ⟨q t, Or.inr ⟨t, rfl⟩, rfl⟩
      have hmem (z : unitInterval × unitInterval) :
          (1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ) ∈ C :=
        hCconv (hpC z.2) (hqC z.2)
          (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)
      let H : unitInterval × unitInterval → U := fun z =>
        ⟨(1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ), hCsub (hmem z)⟩
      have hHcont : Continuous H := by
        change Continuous (fun z : unitInterval × unitInterval =>
          (⟨(1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ),
            hCsub (hmem z)⟩ : U))
        exact (by
          fun_prop : Continuous fun z : unitInterval × unitInterval =>
            (1 - (z.1 : ℝ)) * (p z.2 : ℝ) + (z.1 : ℝ) * (q z.2 : ℝ)).subtype_mk _
      let F : p.Homotopy q :=
        { toFun := H
          continuous_toFun := hHcont
          map_zero_left := by
            intro t
            change H (0, t) = p t
            apply Subtype.ext
            simp only [H]
            norm_num
          map_one_left := by
            intro t
            change H (1, t) = q t
            apply Subtype.ext
            simp only [H]
            norm_num
          prop' := by
            intro s t ht
            change H (s, t) = p t
            apply Subtype.ext
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
            rcases ht with rfl | rfl
            · simp only [H]
              rw [show (p 0 : ℝ) = (x : ℝ) from congrArg Subtype.val p.source,
                show (q 0 : ℝ) = (x : ℝ) from congrArg Subtype.val q.source]
              ring
            · simp only [H]
              rw [show (p 1 : ℝ) = (y : ℝ) from congrArg Subtype.val p.target,
                show (q 1 : ℝ) = (y : ℝ) from congrArg Subtype.val q.target]
              ring }
      exact ⟨F⟩

theorem subsingleton_pathHomotopicQuotient_puncturedReal (x y : ({0}ᶜ : Set ℝ)) :
    Subsingleton (Path.Homotopic.Quotient x y) :=
  subsingleton_pathHomotopicQuotient_of_subset_real x y

theorem pos_or_neg_of_continuous_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f : X → ℝ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) : (∀ x, 0 < f x) ∨ ∀ x, f x < 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  obtain ⟨c, -, hc⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    hf.continuousOn ⟨ha, hb⟩
  exact h c hc

end DifferentialGeometry.Topology
