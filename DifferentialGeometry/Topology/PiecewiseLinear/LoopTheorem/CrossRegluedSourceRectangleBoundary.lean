/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProductCut

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private def rect (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  seamWitnessPlane '' (Icc a b ×ˢ Icc (0 : ℝ) 1)

private def horizontal (a b t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  seamWitnessPlane '' (Icc a b ×ˢ {t})

private theorem mem_rect {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ rect a b ↔ (seamWitnessPlane.symm z).1 ∈ Icc a b ∧
      (seamWitnessPlane.symm z).2 ∈ Icc (0 : ℝ) 1 := mem_image_seamWitnessPlane

private theorem mem_horizontal {a b t : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ horizontal a b t ↔ (seamWitnessPlane.symm z).1 ∈ Icc a b ∧
      (seamWitnessPlane.symm z).2 = t := mem_image_seamWitnessPlane

private theorem isArcBetween_horizontal {a b : ℝ} (hab : a < b) (t : ℝ) :
    Schoenflies.IsArcBetween (horizontal a b t)
      (seamWitnessPlane (a, t)) (seamWitnessPlane (b, t)) := by
  refine ⟨fun r => seamWitnessPlane (a + (b - a) * r, t),
    (seamWitnessPlane.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_const)).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro u _ v _ huv
    have := congrArg Prod.fst (seamWitnessPlane.injective huv)
    dsimp at this
    exact mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hab)) (add_left_cancel this)
  · apply Subset.antisymm
    · rintro z ⟨r, hr, rfl⟩
      refine ⟨(a + (b - a) * r, t), ⟨⟨?_, ?_⟩, rfl⟩, rfl⟩
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) hr.1)
      · have h : (b - a) * r ≤ b - a :=
          mul_le_of_le_one_right (sub_nonneg.mpr hab.le) hr.2
        have h2 : a + (b - a) = b := by ring
        linarith only [h, h2]
    · rintro z ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      have hs' : s = t := hs
      subst s
      refine ⟨(r - a) / (b - a), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr hr.1) (sub_pos.mpr hab).le
      · exact (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hr.2 a)
      · change seamWitnessPlane (a + (b - a) * ((r - a) / (b - a)), t) = _
        apply congrArg seamWitnessPlane
        apply Prod.ext
        · field_simp [(sub_pos.mpr hab).ne']
          ring
        · rfl
  · simp only [mul_zero, add_zero]
  · change seamWitnessPlane (a + (b - a) * 1, t) = seamWitnessPlane (b, t)
    apply congrArg seamWitnessPlane
    exact Prod.ext (by ring) rfl

theorem exists_boundaryParam_four_paths_of_rectangle {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ (p q u v : frontier (seamWitnessPlane '' (Icc a d ×ˢ Icc (0 : ℝ) 1)))
      (σ : Path p q) (τ : Path q u) (υ : Path u v) (φ : Path v p)
      (e : loopCircle ≃ₜ frontier (seamWitnessPlane '' (Icc a d ×ˢ Icc (0 : ℝ) 1))),
      (p : EuclideanSpace ℝ (Fin 2)) = seamWitnessPlane (b, 0) ∧
      (q : EuclideanSpace ℝ (Fin 2)) = seamWitnessPlane (b, 1) ∧
      (u : EuclideanSpace ℝ (Fin 2)) = seamWitnessPlane (c, 1) ∧
      (v : EuclideanSpace ℝ (Fin 2)) = seamWitnessPlane (c, 0) ∧
      Set.range (fun t => (σ t : EuclideanSpace ℝ (Fin 2))) =
        (seamWitnessPlane '' (Icc a b ×ˢ Icc (0 : ℝ) 1)) ∩
          frontier (seamWitnessPlane '' (Icc a d ×ˢ Icc (0 : ℝ) 1)) ∧
      Set.range (fun t => (τ t : EuclideanSpace ℝ (Fin 2))) =
        (seamWitnessPlane '' (Icc b c ×ˢ {(1 : ℝ)})) ∧
      Set.range (fun t => (υ t : EuclideanSpace ℝ (Fin 2))) =
        (seamWitnessPlane '' (Icc c d ×ˢ Icc (0 : ℝ) 1)) ∩
          frontier (seamWitnessPlane '' (Icc a d ×ˢ Icc (0 : ℝ) 1)) ∧
      Set.range (fun t => (φ t : EuclideanSpace ℝ (Fin 2))) =
        (seamWitnessPlane '' (Icc b c ×ˢ {(0 : ℝ)})) ∧
      (∀ θ, e θ = pathToCircle (σ.trans (τ.trans (υ.trans φ))) θ) ∧
      Function.Injective σ ∧ Function.Injective τ ∧
      Function.Injective υ ∧ Function.Injective φ := by
  have hleft := (isCutPair_seamWitnessPlane_rectangle_traces
    hab (hbc.trans hcd)).2.1.snd
  have hright := (isCutPair_seamWitnessPlane_rectangle_traces
    (hab.trans hbc) hcd).2.2.2.snd.reverse
  have hthree : ∀ z ∈ rect c d ∩ frontier (rect a d),
      z ∈ horizontal b c 0 → z = seamWitnessPlane (c, 0) := by
    intro z hz hbot
    have h₁ := mem_rect.mp hz.1
    have h₂ := mem_horizontal.mp hbot
    apply seamWitnessPlane.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Prod.ext (le_antisymm h₂.1.2 h₁.1.1) h₂.2
  have htwo : ∀ z ∈ horizontal b c 1,
      z ∈ (rect c d ∩ frontier (rect a d)) ∪
        horizontal b c 0 → z = seamWitnessPlane (c, 1) := by
    intro z hz hz'
    have h₂ := mem_horizontal.mp hz
    rcases hz' with hz' | hz'
    · have h₃ := mem_rect.mp hz'.1
      apply seamWitnessPlane.symm.injective
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Prod.ext (le_antisymm h₂.1.2 h₃.1.1) h₂.2
    · have h₄ := mem_horizontal.mp hz'
      exact absurd (h₂.2.symm.trans h₄.2) one_ne_zero
  have hone : ∀ z ∈ rect a b ∩ frontier (rect a d),
      z ∈ horizontal b c 1 ∪
        ((rect c d ∩ frontier (rect a d)) ∪
          horizontal b c 0) →
        z = seamWitnessPlane (b, 0) ∨ z = seamWitnessPlane (b, 1) := by
    intro z hz hz'
    have h₁ := mem_rect.mp hz.1
    rcases hz' with hz' | hz' | hz'
    · have h₂ := mem_horizontal.mp hz'
      right
      apply seamWitnessPlane.symm.injective
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Prod.ext (le_antisymm h₁.1.2 h₂.1.1) h₂.2
    · have h₃ := mem_rect.mp hz'.1
      exact absurd (le_trans h₃.1.1 h₁.1.2) (not_le.mpr hbc)
    · have h₄ := mem_horizontal.mp hz'
      left
      apply seamWitnessPlane.symm.injective
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact Prod.ext (le_antisymm h₁.1.2 h₄.1.1) h₄.2
  have hfront : frontier (rect a d) =
      (rect a b ∩ frontier (rect a d)) ∪
        (horizontal b c 1 ∪
          ((rect c d ∩ frontier (rect a d)) ∪
            horizontal b c 0)) := by
    ext z
    have hfrontz : z ∈ frontier (rect a d) ↔
        ((seamWitnessPlane.symm z).1 ∈ Icc a d ∧
          ((seamWitnessPlane.symm z).2 = 0 ∨ (seamWitnessPlane.symm z).2 = 1)) ∨
        (((seamWitnessPlane.symm z).1 = a ∨ (seamWitnessPlane.symm z).1 = d) ∧
          (seamWitnessPlane.symm z).2 ∈ Icc (0 : ℝ) 1) :=
      mem_frontier_seamWitnessPlane_image_Icc_prod
        (le_trans (le_of_lt hab) (le_trans (le_of_lt hbc) (le_of_lt hcd)))
    simp only [mem_union, mem_inter_iff, mem_rect, mem_horizontal, hfrontz,
      mem_Icc]
    constructor
    · rintro (⟨hs, ht | ht⟩ | ⟨hs | hs, ht⟩)
      · by_cases h : (seamWitnessPlane.symm z).1 ≤ b
        · exact Or.inl ⟨⟨⟨hs.1, h⟩, by rw [ht]; exact ⟨le_refl 0, zero_le_one⟩⟩,
            Or.inl ⟨hs, Or.inl ht⟩⟩
        · by_cases h' : c ≤ (seamWitnessPlane.symm z).1
          · exact Or.inr (Or.inr (Or.inl
              ⟨⟨⟨h', hs.2⟩, by rw [ht]; exact ⟨le_refl 0, zero_le_one⟩⟩,
                Or.inl ⟨hs, Or.inl ht⟩⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨le_of_lt (not_le.mp h),
              le_of_lt (not_le.mp h')⟩, ht⟩))
      · by_cases h : (seamWitnessPlane.symm z).1 ≤ b
        · exact Or.inl ⟨⟨⟨hs.1, h⟩, by rw [ht]; exact ⟨zero_le_one, le_refl 1⟩⟩,
            Or.inl ⟨hs, Or.inr ht⟩⟩
        · by_cases h' : c ≤ (seamWitnessPlane.symm z).1
          · exact Or.inr (Or.inr (Or.inl
              ⟨⟨⟨h', hs.2⟩, by rw [ht]; exact ⟨zero_le_one, le_refl 1⟩⟩,
                Or.inl ⟨hs, Or.inr ht⟩⟩))
          · exact Or.inr (Or.inl ⟨⟨le_of_lt (not_le.mp h),
              le_of_lt (not_le.mp h')⟩, ht⟩)
      · exact Or.inl ⟨⟨by rw [hs]; exact ⟨le_refl a, le_of_lt hab⟩, ht⟩,
          Or.inr ⟨Or.inl hs, ht⟩⟩
      · exact Or.inr (Or.inr (Or.inl
          ⟨⟨by rw [hs]; exact ⟨le_of_lt hcd, le_refl d⟩, ht⟩,
            Or.inr ⟨Or.inr hs, ht⟩⟩))
    · rintro (⟨-, h⟩ | ⟨hs, ht⟩ | ⟨-, h⟩ | ⟨hs, ht⟩)
      · exact h
      · exact Or.inl ⟨⟨le_trans (le_of_lt hab) hs.1,
          le_trans hs.2 (le_of_lt hcd)⟩, Or.inr ht⟩
      · exact h
      · exact Or.inl ⟨⟨le_trans (le_of_lt hab) hs.1,
          le_trans hs.2 (le_of_lt hcd)⟩, Or.inl ht⟩
  obtain ⟨p, q, u, v, σ, τ, υ, φ, e, hbody, hinj⟩ :=
    exists_injective_boundaryParam_four_paths hleft (isArcBetween_horizontal hbc 1)
      hright (isArcBetween_horizontal hbc 0).reverse hthree htwo hone hfront
  exact ⟨p, q, u, v, σ, τ, υ, φ, e, hbody.1, hbody.2.1, hbody.2.2.1,
    hbody.2.2.2.1, hbody.2.2.2.2.1, hbody.2.2.2.2.2.1,
    hbody.2.2.2.2.2.2.1, hbody.2.2.2.2.2.2.2.1, hbody.2.2.2.2.2.2.2.2, hinj⟩

end DifferentialGeometry.Topology.PiecewiseLinear
