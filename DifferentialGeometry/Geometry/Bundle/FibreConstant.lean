module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Bundle

theorem exists_contMDiffOn_descend_of_fibreConst
    {HE HB X E F B : Type*}
    [TopologicalSpace HE] [TopologicalSpace HB]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [TopologicalSpace B]
    {IE : ModelWithCorners ℝ E HE} {IB : ModelWithCorners ℝ F HB}
    [ChartedSpace HE X] [IsManifold IE ∞ X]
    [ChartedSpace HB B] [IsManifold IB ∞ B]
    (π : X → B) (V : TopologicalSpace.Opens B) (hπ : ContMDiff IE IB ∞ π)
    (hsec : ∀ b ∈ V, ∃ (U : TopologicalSpace.Opens B) (s : U → X),
      b ∈ U ∧ ContMDiff IB IE ∞ s ∧ ∀ c : U, π (s c) = c)
    (f : X → ℝ) (hf : ContMDiffOn IE 𝓘(ℝ, ℝ) ∞ f (π ⁻¹' (V : Set B)))
    (hconst : ∀ x y : X, π x ∈ V → π y = π x → f x = f y) :
    ∃ g : B → ℝ, ContMDiffOn IB 𝓘(ℝ, ℝ) ∞ g V ∧
      ∀ x : X, π x ∈ V → f x = g (π x) := by
  classical
  let g : B → ℝ := fun b =>
    if h : ∃ x : X, π x = b then f (Classical.choose h) else 0
  have hg_apply : ∀ x : X, π x ∈ V → f x = g (π x) := by
    intro x hx
    have h : ∃ y : X, π y = π x := ⟨x, rfl⟩
    change f x = (if h : ∃ y : X, π y = π x then f (Classical.choose h) else 0)
    rw [dite_eq_left h]
    exact hconst x (Classical.choose h) hx (Classical.choose_spec h)
  have hg : ContMDiffOn IB 𝓘(ℝ, ℝ) ∞ g V := by
    refine contMDiffOn_of_locally_contMDiffOn ?_
    intro b hb
    obtain ⟨U, s, hbU, hs, hproj⟩ := hsec b hb
    refine ⟨(U : Set B), U.isOpen, hbU, ?_⟩
    have hcomp : ContMDiffOn IB 𝓘(ℝ, ℝ) ∞ (fun c : U => f (s c))
        (Subtype.val ⁻¹' (V : Set B)) := by
      intro c hc
      have hscV : π (s c) ∈ V := by
        rw [hproj c]
        exact hc
      have hpre : IsOpen (π ⁻¹' (V : Set B)) := V.isOpen.preimage hπ.continuous
      have hf_at : ContMDiffAt IE 𝓘(ℝ, ℝ) ∞ f (s c) :=
        (hf (s c) hscV).contMDiffAt (hpre.mem_nhds hscV)
      have hs_at : ContMDiffAt IB IE ∞ s c := hs c
      exact (hf_at.comp c hs_at).contMDiffWithinAt
    have hcongr : ∀ c ∈ Subtype.val ⁻¹' (V : Set B), g (c : B) = f (s c) := by
      intro c hc
      have hscV : π (s c) ∈ V := by
        rw [hproj c]
        exact hc
      simpa [hproj c] using (hg_apply (s c) hscV).symm
    have hgU : ContMDiffOn IB 𝓘(ℝ, ℝ) ∞ (fun c : U => g (c : B))
        (Subtype.val ⁻¹' (V : Set B)) := hcomp.congr hcongr
    intro c hc
    have hcU : c ∈ U := hc.2
    have hcV : c ∈ V := hc.1
    have hcUV : (⟨c, hcU⟩ : U) ∈ (Subtype.val ⁻¹' (V : Set B) : Set U) := hcV
    have hg_at_U : ContMDiffAt IB 𝓘(ℝ, ℝ) ∞ (fun x : U => g (x : B)) ⟨c, hcU⟩ :=
      (hgU ⟨c, hcU⟩ hcUV).contMDiffAt
        ((V.isOpen.preimage continuous_subtype_val).mem_nhds hcUV)
    exact ((contMDiffAt_subtype_iff (U := U) (f := g)).mp hg_at_U).contMDiffWithinAt
  exact ⟨g, hg, hg_apply⟩

end DifferentialGeometry.Bundle
