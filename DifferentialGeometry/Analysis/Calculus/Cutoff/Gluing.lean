module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped ContDiff Topology

theorem exists_contDiff_eqOn_of_compact_subset_open_cover
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U₀ U₁ V : Set E} (hK : IsCompact K)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hV : IsOpen V)
    (hdisj : Disjoint U₀ U₁) (hcover : K ⊆ U₀ ∪ U₁ ∪ V)
    {f₀ f₁ f₂ : E → F} (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) (h₀ : Set.EqOn f₀ f₂ (U₀ ∩ V))
    (h₁ : Set.EqOn f₁ f₂ (U₁ ∩ V)) :
    ∃ (g : E → F) (W : Set E), ContDiff ℝ ∞ g ∧ IsOpen W ∧ K ⊆ W ∧
      Set.EqOn g f₀ (W ∩ U₀) ∧ Set.EqOn g f₁ (W ∩ U₁) ∧
      Set.EqOn g f₂ (W ∩ V) := by
  classical
  let f : E → F := fun x => if x ∈ U₀ then f₀ x else if x ∈ U₁ then f₁ x else f₂ x
  have he₀ : Set.EqOn f f₀ U₀ := fun x hx => by simp only [f, ite_eq_left hx]
  have he₁ : Set.EqOn f f₁ U₁ := by
    intro x hx
    have hx₀ : x ∉ U₀ := fun hy => Set.disjoint_left.mp hdisj hy hx
    simp only [f, ite_eq_right hx₀, ite_eq_left hx]
  have he₂ : Set.EqOn f f₂ V := by
    intro x hx
    by_cases hx₀ : x ∈ U₀
    · exact (he₀ hx₀).trans (h₀ ⟨hx₀, hx⟩)
    by_cases hx₁ : x ∈ U₁
    · exact (he₁ hx₁).trans (h₁ ⟨hx₁, hx⟩)
    simp only [f, ite_eq_right hx₀, ite_eq_right hx₁]
  have hf : ContDiffOn ℝ ∞ f (U₀ ∪ U₁ ∪ V) :=
    ((hf₀.contDiffOn.congr (fun _ hx => he₀ hx)).union_of_isOpen
      (hf₁.contDiffOn.congr (fun _ hx => he₁ hx)) hU₀ hU₁).union_of_isOpen
        (hf₂.contDiffOn.congr (fun _ hx => he₂ hx)) (hU₀.union hU₁) hV
  obtain ⟨χ, hχ, _, hχone, hχsupport, _⟩ :=
    exists_bump_compact hK ((hU₀.union hU₁).union hV) hcover
  obtain ⟨W, hW, hKW, hWone⟩ := mem_nhdsSet_iff_exists.mp hχone
  refine ⟨fun x => χ x • f x, W,
    contDiff_cutoff_smul ((hU₀.union hU₁).union hV) hχ hχsupport hf,
    hW, hKW, ?_, ?_, ?_⟩
  · intro x hx
    change χ x • f x = f₀ x
    rw [show χ x = 1 from hWone hx.1, one_smul]
    exact he₀ hx.2
  · intro x hx
    change χ x • f x = f₁ x
    rw [show χ x = 1 from hWone hx.1, one_smul]
    exact he₁ hx.2
  · intro x hx
    change χ x • f x = f₂ x
    rw [show χ x = 1 from hWone hx.1, one_smul]
    exact he₂ hx.2

end DifferentialGeometry.Analysis
