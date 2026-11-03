module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem exists_mul_le_of_continuousOn_pos {f : ℝ → ℝ} {σ0 : ℝ}
    (hcont : ContinuousOn f (Icc σ0 1))
    (hpos : ∀ s ∈ Icc σ0 (1 / 2), 0 < f s) :
    ∀ ε > 0, ∃ δ > 0, δ ≤ 1 / 2 ∧
      ∀ s t, σ0 ≤ s → s ≤ 1 / 2 → 0 ≤ t → t ≤ δ → f (s + t) ≤ (1 + ε) * f s := by
  intro ε hε
  by_cases hσ : σ0 ≤ 1 / 2
  · have hne : (Icc σ0 (1 / 2)).Nonempty := ⟨σ0, le_rfl, hσ⟩
    have hcont' : ContinuousOn f (Icc σ0 (1 / 2)) :=
      hcont.mono fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
    obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont'
    have hfx0 : 0 < f x0 := hpos x0 hx0
    have huc : UniformContinuousOn f (Icc σ0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont
    obtain ⟨δ0, hδ0, hδ0f⟩ :=
      Metric.uniformContinuousOn_iff.mp huc (ε * f x0) (by positivity)
    refine ⟨min (δ0 / 2) (1 / 2), by positivity, min_le_right _ _, ?_⟩
    intro s t hs hs2 ht htδ
    have hs1 : s ∈ Icc σ0 1 := ⟨hs, hs2.trans (by norm_num)⟩
    have ht2 : t ≤ 1 / 2 := htδ.trans (min_le_right _ _)
    have hst : s + t ∈ Icc σ0 1 := ⟨by linarith, by linarith⟩
    have htδ0 : t < δ0 := lt_of_le_of_lt (htδ.trans (min_le_left _ _)) (by linarith)
    have hdist : dist (s + t) s < δ0 := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hd := hδ0f (s + t) hst s hs1 hdist
    have hde : |f (s + t) - f s| < ε * f x0 := by
      simpa only [Real.dist_eq] using hd
    have hupper : f (s + t) - f s < ε * f x0 := (abs_lt.mp hde).2
    have hle : f x0 ≤ f s := (isMinOn_iff.mp hmin) s ⟨hs, hs2⟩
    have hmul : ε * f x0 ≤ ε * f s := mul_le_mul_of_nonneg_left hle hε.le
    nlinarith
  · refine ⟨1 / 2, by norm_num, le_rfl, ?_⟩
    intro s t hs hs2 _ _
    exact (hσ (le_trans hs hs2)).elim

end DifferentialGeometry.Analysis
