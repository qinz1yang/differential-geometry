/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossRegluedSourceProductCut
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Separation.Connected
public import DifferentialGeometry.Topology.PiecewiseLinear.PLGluing

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem preimage_frontier_of_isPLHomeomorphOn_of_subset
    {P Q W : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hP : IsClosed P) (hQW : Q ⊆ W)
    (hf : IsPLHomeomorphOn f P Q) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ P) (hxf : f x ∈ frontier W) : x ∈ frontier P := by
  exact IsPLHomeomorphOn.preimage_frontier_of_subset hf (by simp) hP hQW hx hxf

theorem preimage_boundary_eq_frontier_of_cross_reglued_source
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {D H G : SingularTwoCell M} {BdM : Set M}
    {P Q P' Q' U₁ U₂ U₃ A C R₀ T₀ R T :
      Set (EuclideanSpace ℝ (Fin 2))}
    {p q a₀ a₁ a b : EuclideanSpace ℝ (Fin 2)}
    {f₁ f₂ h f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hDproper : D.domain ∩ D ⁻¹' BdM = frontier D.domain)
    (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q)
    (hP' : IsPLBall 2 P') (hQ' : IsPLBall 2 Q')
    (hHdomain : H.domain = P ∪ Q) (hGdomain : G.domain = P' ∪ Q')
    (hf₁ : IsPLHomeomorphOn f₁ P U₁)
    (hf₂ : IsPLHomeomorphOn f₂ Q U₂)
    (hh : IsPLHomeomorphOn h P' H.domain)
    (hf₃ : IsPLHomeomorphOn f₃ Q' U₃)
    (hU₁sub : U₁ ⊆ D.domain) (hU₂sub : U₂ ⊆ D.domain)
    (hU₃sub : U₃ ⊆ D.domain)
    (hf₁seam : f₁ '' (P ∩ Q) = A)
    (hf₃seam : f₃ '' (P' ∩ Q') = C)
    (hH₁ : EqOn H (D ∘ f₁) P) (hH₂ : EqOn H (D ∘ f₂) Q)
    (hGH : EqOn G (H ∘ h) P') (hG₃ : EqOn G (D ∘ f₃) Q')
    (hcutP : Schoenflies.IsCutPair (frontier P) a₀ a₁ (P ∩ Q) R₀)
    (hcutQ : Schoenflies.IsCutPair (frontier Q) a₀ a₁ (P ∩ Q) T₀)
    (hfrontH : frontier H.domain = R₀ ∪ T₀)
    (hf₁a₀ : f₁ a₀ = p) (hf₁a₁ : f₁ a₁ = q)
    (hcut₁ : Schoenflies.IsCutPair (frontier U₁)
      p q A (U₁ ∩ frontier D.domain))
    (hcutP' : Schoenflies.IsCutPair (frontier P') a b (P' ∩ Q') R)
    (hcutQ' : Schoenflies.IsCutPair (frontier Q') a b (P' ∩ Q') T)
    (hfrontG : frontier G.domain = R ∪ T)
    (hcut₃ : Schoenflies.IsCutPair (frontier U₃)
      (f₃ a) (f₃ b) C (U₃ ∩ frontier D.domain))
    (hRboundary : ∀ x ∈ R, (H ∘ h) x ∈ BdM)
    (hTboundary : ∀ x ∈ T, (D ∘ f₃) x ∈ BdM) :
    G.domain ∩ G ⁻¹' BdM = frontier G.domain := by
  have hleft₁ : ∀ x ∈ P, (D ∘ f₁) x ∈ BdM → x ∈ frontier P := by
    intro x hx hxb
    change D (f₁ x) ∈ BdM at hxb
    have hfx : f₁ x ∈ frontier D.domain := by
      rw [← hDproper]
      exact ⟨hU₁sub (hf₁.bijOn.mapsTo hx), hxb⟩
    exact preimage_frontier_of_isPLHomeomorphOn_of_subset
      hP.isPolyhedron.isClosed hU₁sub hf₁ hx hfx
  have hright₁ : ∀ x ∈ Q, (D ∘ f₂) x ∈ BdM → x ∈ frontier Q := by
    intro x hx hxb
    change D (f₂ x) ∈ BdM at hxb
    have hfx : f₂ x ∈ frontier D.domain := by
      rw [← hDproper]
      exact ⟨hU₂sub (hf₂.bijOn.mapsTo hx), hxb⟩
    exact preimage_frontier_of_isPLHomeomorphOn_of_subset
      hQ.isPolyhedron.isClosed hU₂sub hf₂ hx hfx
  have hseam₁ : ∀ x ∈ P ∩ Q, (D ∘ f₁) x ∈ BdM → x = a₀ ∨ x = a₁ := by
    intro x hx hxb
    change D (f₁ x) ∈ BdM at hxb
    have hfx : f₁ x ∈ frontier D.domain := by
      rw [← hDproper]
      exact ⟨hU₁sub (hf₁.bijOn.mapsTo hx.1), hxb⟩
    have hfxA : f₁ x ∈ A := by
      rw [← hf₁seam]
      exact ⟨x, hx, rfl⟩
    have hfxTrace : f₁ x ∈ U₁ ∩ frontier D.domain :=
      ⟨hf₁.bijOn.mapsTo hx.1, hfx⟩
    rcases hcut₁.inter_eq.subset ⟨hfxA, hfxTrace⟩ with hxp | hxq
    · left
      have ha₀ : a₀ ∈ P ∩ Q := hcutP.fst.left_mem
      exact hf₁.bijOn.injOn hx.1 ha₀.1 (hxp.trans hf₁a₀.symm)
    · right
      have ha₁ : a₁ ∈ P ∩ Q := hcutP.fst.right_mem
      exact hf₁.bijOn.injOn hx.1 ha₁.1 (hxq.trans hf₁a₁.symm)
  have hHforward : H.domain ∩ H ⁻¹' BdM ⊆ frontier H.domain :=
    preimage_boundary_subset_frontier_of_two_piece_glue hHdomain
      hleft₁ hright₁ hseam₁ hcutP hcutQ hfrontH hH₁ hH₂
  have hleft₂ : ∀ x ∈ P', (H ∘ h) x ∈ BdM → x ∈ frontier P' := by
    intro x hx hxb
    change H (h x) ∈ BdM at hxb
    have hxH : h x ∈ H.domain := hh.bijOn.mapsTo hx
    have hHxfront : h x ∈ frontier H.domain := hHforward ⟨hxH, hxb⟩
    exact preimage_frontier_of_isPLHomeomorphOn_of_subset
      hP'.isPolyhedron.isClosed
      subset_rfl hh hx hHxfront
  have hright₂ : ∀ x ∈ Q', (D ∘ f₃) x ∈ BdM → x ∈ frontier Q' := by
    intro x hx hxb
    change D (f₃ x) ∈ BdM at hxb
    have hfx : f₃ x ∈ frontier D.domain := by
      rw [← hDproper]
      exact ⟨hU₃sub (hf₃.bijOn.mapsTo hx), hxb⟩
    exact preimage_frontier_of_isPLHomeomorphOn_of_subset
      hQ'.isPolyhedron.isClosed hU₃sub hf₃ hx hfx
  have hseam₂ : ∀ x ∈ P' ∩ Q', (H ∘ h) x ∈ BdM → x = a ∨ x = b := by
    intro x hx hxb
    have hFxb : (D ∘ f₃) x ∈ BdM := by
      rw [← hG₃ hx.2, hGH hx.1]
      exact hxb
    change D (f₃ x) ∈ BdM at hFxb
    have hfx : f₃ x ∈ frontier D.domain := by
      rw [← hDproper]
      exact ⟨hU₃sub (hf₃.bijOn.mapsTo hx.2), hFxb⟩
    have hfxC : f₃ x ∈ C := by
      rw [← hf₃seam]
      exact ⟨x, hx, rfl⟩
    have hfxTrace : f₃ x ∈ U₃ ∩ frontier D.domain :=
      ⟨hf₃.bijOn.mapsTo hx.2, hfx⟩
    rcases hcut₃.inter_eq.subset ⟨hfxC, hfxTrace⟩ with hxa | hxb'
    · left
      have ha : a ∈ P' ∩ Q' := hcutP'.fst.left_mem
      exact hf₃.bijOn.injOn hx.2 ha.2 hxa
    · right
      have hb : b ∈ P' ∩ Q' := hcutP'.fst.right_mem
      exact hf₃.bijOn.injOn hx.2 hb.2 hxb'
  exact preimage_boundary_eq_frontier_of_two_piece_glue hP' hQ'
    hGdomain hleft₂ hright₂ hseam₂ hRboundary hTboundary hcutP' hcutQ'
    hfrontG hGH hG₃

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private noncomputable def rect (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  seamWitnessPlane '' (Icc a b ×ˢ Icc (0 : ℝ) 1)

private noncomputable def horizontal (a b t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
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
