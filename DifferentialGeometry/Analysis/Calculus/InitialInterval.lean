module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Topology.Compactness.TimeInterval

@[expose] public section

noncomputable section

open Set Filter Metric

namespace DifferentialGeometry.Analysis

theorem exists_pos_forall_mem_Icc_norm_apply_sub_le
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {T r : ℝ} (hT : 0 < T) (hr : 0 < r) (L : E →L[ℝ] F)
    {W₁ W₂ : ℝ → E} {f₀ : E}
    (hW₁ : ContinuousOn W₁ (Icc 0 T)) (hW₂ : ContinuousOn W₂ (Icc 0 T))
    (h₁ : W₁ 0 = f₀) (h₂ : W₂ 0 = f₀) :
    ∃ δ > 0, δ ≤ T ∧ ∀ t ∈ Icc 0 δ,
      ‖L (W₁ t - f₀)‖ ≤ r ∧ ‖L (W₂ t - f₀)‖ ≤ r := by
  let Φ : ℝ × ℝ → F × F := fun p => (L (W₁ p.2 - f₀), L (W₂ p.2 - f₀))
  have h₁' : ContinuousOn (fun t => L (W₁ t - f₀)) (Icc 0 T) :=
    L.continuous.comp_continuousOn (hW₁.sub continuousOn_const)
  have h₂' : ContinuousOn (fun t => L (W₂ t - f₀)) (Icc 0 T) :=
    L.continuous.comp_continuousOn (hW₂.sub continuousOn_const)
  have hΦ : ContinuousOn Φ (({0} : Set ℝ) ×ˢ Icc 0 T) :=
    (h₁'.prodMk h₂').comp continuousOn_snd (fun _ hp => hp.2)
  have hinit : ∀ x ∈ ({0} : Set ℝ),
      Φ (x, 0) ∈ ball (0 : F) r ×ˢ ball (0 : F) r := by
    intro x _
    simp only [Φ, h₁, h₂, sub_self, map_zero, mem_prod,
      mem_ball, dist_self]
    exact ⟨hr, hr⟩
  obtain ⟨δ, hδ, hδT, hδΦ⟩ := IsCompact.exists_Icc_mapsTo_of_continuousOn
    isCompact_singleton hT (isOpen_ball.prod isOpen_ball) hΦ hinit
  refine ⟨δ, hδ, by simpa only [sub_zero] using hδT, ?_⟩
  intro t ht
  have hp := hδΦ 0 (mem_singleton 0) t (by simpa only [zero_add] using ht)
  have hb : ‖L (W₁ t - f₀)‖ < r ∧ ‖L (W₂ t - f₀)‖ < r := by
    simpa only [Φ, mem_prod, mem_ball, dist_zero_right] using hp
  exact ⟨hb.1.le, hb.2.le⟩

end DifferentialGeometry.Analysis
