module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Analysis.Analytic.Linear

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Geometry

theorem analytic_zeros_finite_or_eqOn {g : ℝ → ℝ} {a b : ℝ}
    (hg : AnalyticOnNhd ℝ g (Icc a b)) :
    EqOn g 0 (Icc a b) ∨ {t | t ∈ Icc a b ∧ g t = 0}.Finite := by
  by_cases h : ∃ t₀ ∈ Icc a b, g =ᶠ[𝓝 t₀] 0
  · obtain ⟨t₀, ht₀, hev⟩ := h
    exact Or.inl (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc ht₀ hev)
  · right
    have hne : ∀ t ∈ Icc a b, ∀ᶠ x in 𝓝[≠] t, g x ≠ 0 := by
      intro t ht
      rcases (hg t ht).eventually_eq_zero_or_eventually_ne_zero with h0 | h1
      · exact (h ⟨t, ht, h0⟩).elim
      · exact h1
    have hclosed : IsClosed {t | t ∈ Icc a b ∧ g t = 0} :=
      hg.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcpt : IsCompact {t | t ∈ Icc a b ∧ g t = 0} :=
      isCompact_Icc.of_isClosed_subset hclosed fun t ht => ht.1
    have hdisc : IsDiscrete {t | t ∈ Icc a b ∧ g t = 0} := by
      rw [isDiscrete_iff_nhdsNE]
      intro t ht
      rw [Filter.inf_principal_eq_bot]
      filter_upwards [hne t ht.1] with x hx hxZ using hx hxZ.2
    exact hcpt.finite hdisc

theorem analytic_arcs_finite_intersection {γ : ℝ → ℂ} {w : ℂ → ℝ} {a b : ℝ}
    (hγ : AnalyticOnNhd ℝ γ (Icc a b)) (hw : AnalyticOnNhd ℝ w (γ '' Icc a b)) :
    (∀ t ∈ Icc a b, w (γ t) = 0) ∨ {t | t ∈ Icc a b ∧ w (γ t) = 0}.Finite := by
  have hg : AnalyticOnNhd ℝ (w ∘ γ) (Icc a b) := fun t ht =>
    (hw (γ t) ⟨t, ht, rfl⟩).comp (hγ t ht)
  rcases analytic_zeros_finite_or_eqOn hg with h | h
  · exact Or.inl fun t ht => h ht
  · exact Or.inr h

theorem arc_inter_zeroSet_arc_finite {γ β : ℝ → ℂ} {w : ℂ → ℝ} {a b c d : ℝ}
    (hγ : AnalyticOnNhd ℝ γ (Icc a b)) (hw : AnalyticOnNhd ℝ w (γ '' Icc a b))
    (hβ : ∀ s ∈ Icc c d, w (β s) = 0) (hnot : ∃ t ∈ Icc a b, w (γ t) ≠ 0) :
    {t | t ∈ Icc a b ∧ γ t ∈ β '' Icc c d}.Finite := by
  rcases analytic_arcs_finite_intersection hγ hw with h | h
  · obtain ⟨t, ht, hne⟩ := hnot
    exact absurd (h t ht) hne
  · refine h.subset ?_
    rintro t ⟨ht, s, hs, hst⟩
    refine ⟨ht, ?_⟩
    rw [← hst]
    exact hβ s hs

theorem realAxis_inter_imagAxis_finite :
    {t : ℝ | t ∈ Icc (-1 : ℝ) 1 ∧
      (t : ℂ) ∈ (fun s : ℝ => (s : ℂ) * Complex.I) '' Icc (-1 : ℝ) 1}.Finite :=
  arc_inter_zeroSet_arc_finite (w := Complex.reCLM)
    (Complex.ofRealCLM.analyticOnNhd _) (Complex.reCLM.analyticOnNhd _)
    (fun s _ => by simp)
    ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩

end DifferentialGeometry.Geometry
