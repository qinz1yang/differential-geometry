module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem exists_contMDiff_subtype_lift_of_mapsTo_uIcc {n : ℕ∞} {γ : ℝ → M} {a b : ℝ}
    (U : Opens M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ)
    (hstay : MapsTo γ (uIcc a b) U) :
    ∃ Γ : ℝ → U, ContMDiff 𝓘(ℝ, ℝ) I n Γ ∧
      ∀ t ∈ uIcc a b, (Subtype.val ∘ Γ) =ᶠ[𝓝 t] γ := by
  classical
  let η : ℝ → U := fun t => if ht : γ t ∈ U then ⟨γ t, ht⟩
    else ⟨γ a, hstay left_mem_uIcc⟩
  have hV : IsOpen (γ ⁻¹' (U : Set M)) := U.isOpen.preimage hγ.continuous
  have hηEq (t : ℝ) (ht : γ t ∈ U) : (Subtype.val ∘ η) =ᶠ[𝓝 t] γ := by
    filter_upwards [hV.mem_nhds ht] with s hs
    change γ s ∈ U at hs
    simp only [η, Function.comp_apply, dite_eq_left hs]
  have hη : ContMDiffOn 𝓘(ℝ, ℝ) I n η (γ ⁻¹' (U : Set M)) := by
    intro t ht
    have hval : ContMDiffAt 𝓘(ℝ, ℝ) I n (Subtype.val ∘ η) t :=
      hγ.contMDiffAt.congr_of_eventuallyEq (hηEq t ht)
    have hsub : ContMDiffWithinAt 𝓘(ℝ, ℝ) I n η univ t := by
      exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
        (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) I (↑n)) η univ t).mp
          hval.contMDiffWithinAt
    exact (show ContMDiffAt 𝓘(ℝ, ℝ) I n η t from hsub).contMDiffWithinAt
  obtain ⟨Γ, hΓ, hEq⟩ := hη.exists_extension_uIcc hV hstay
  refine ⟨Γ, hΓ, ?_⟩
  intro t ht
  exact ((hEq t ht).fun_comp Subtype.val).trans (hηEq t (hstay ht))

end DifferentialGeometry.Topology.Manifold
