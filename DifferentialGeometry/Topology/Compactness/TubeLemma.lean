module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_box_subset_of_continuousOn {S Z : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Z] {F : S × ℝ × ℝ → Z} {Ω : Set (S × ℝ × ℝ)} {T : Set Z}
    (hΩ : IsOpen Ω) (hF : ContinuousOn F Ω) (hT : IsOpen T) (z₀ : ℝ × ℝ)
    (hz₀ : ∀ s, (s, z₀) ∈ Ω ∧ F (s, z₀) ∈ T) :
    ∃ η > 0, ∀ s X Y, |X - z₀.1| < η → |Y - z₀.2| < η →
      (s, (X, Y)) ∈ Ω ∧ F (s, (X, Y)) ∈ T := by
  have hS : IsOpen (Ω ∩ F ⁻¹' T) := hF.isOpen_inter_preimage hΩ hT
  have hsub : (univ : Set S) ×ˢ ({z₀} : Set (ℝ × ℝ)) ⊆ Ω ∩ F ⁻¹' T := by
    rintro ⟨s, z⟩ ⟨-, hz⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hz₀ s
  obtain ⟨U, V, -, hV, hU, hzV, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hS hsub
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hV z₀ (hzV rfl)
  refine ⟨η, hη, fun s X Y hX hY => ?_⟩
  have hmem : (X, Y) ∈ Metric.ball z₀ η := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hX, hY⟩
  exact hUV ⟨hU (mem_univ s), hball hmem⟩

theorem exists_box_subset_of_isOpen_Icc_prod {V : Set (ℝ × ℝ)} (hV : IsOpen V) {a b : ℝ} (hab : a ≤ b)
    (hK : Icc a b ×ˢ ({0} : Set ℝ) ⊆ V) :
    ∃ ε > 0, Ioo (a - ε) (b + ε) ×ˢ Ioo (-ε) ε ⊆ V := by
  obtain ⟨r, hr, hrV⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hV hK
  refine ⟨r / 2, by linarith, fun p hp => hrV ?_⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨(max a (min p.1 b), 0), ⟨⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
  constructor
  · rcases le_total p.1 b with h1 | h1
    · rw [min_eq_left h1]
      rcases le_total a p.1 with h2 | h2
      · rw [max_eq_right h2, sub_self, abs_zero]
        exact hr
      · rw [max_eq_left h2, abs_lt]
        constructor <;> linarith [hp.1.1]
    · rw [min_eq_right h1, max_eq_right hab, abs_lt]
      constructor <;> linarith [hp.1.2]
  · rw [abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]

end DifferentialGeometry.Topology
