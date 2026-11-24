module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith

@[expose] public section

section RightSlope

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem exists_right_slope_bound_data (k : ℝ) (hk : 0 ≤ k) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc (0 : ℝ) 1) ∧
      ∀ v ∈ Ico (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ 1 →
        (F (v + h) - F v) / h ≤ k * F v + ε := by
  refine ⟨fun _ => 1, continuousOn_const,
    fun v hv ε hε => ⟨1, one_pos, fun h hh hb => ?_⟩⟩
  rw [sub_self, zero_div]
  linarith [hk, hε]

end DifferentialGeometry.Analysis

end

end RightSlope

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem upperRightSlope_le_of_le_competitor {F A : ℝ → ℝ} {t c : ℝ}
    (hF : F t = A t) (hcomp : ∀ h > 0, F (t + h) ≤ A (t + h))
    (htend : Tendsto (fun h : ℝ => (A (t + h) - A t) / h) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ,
      (F (t + h) - F t) / h ≤ c + ε := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp htend) (ε / 2) hε2
  refine ⟨δ, hδpos, fun h hh => ?_⟩
  have hpos : 0 < h := hh.1
  have hdist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact hh.2
  have hlt : (A (t + h) - A t) / h < c + ε / 2 := by
    have h1 := hδ (Set.mem_Ioi.mpr hpos) hdist
    rw [Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).2]
  have hsub : F (t + h) - F t ≤ A (t + h) - A t := by
    linarith only [hcomp h hpos, hF]
  have hstep : (F (t + h) - F t) / h ≤ (A (t + h) - A t) / h :=
    div_le_div_of_nonneg_right hsub hpos.le
  linarith only [hstep, hlt.le, hε]

end DifferentialGeometry.Analysis
