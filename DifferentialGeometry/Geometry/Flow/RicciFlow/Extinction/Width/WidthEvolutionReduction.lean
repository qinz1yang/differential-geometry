module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Analysis.ODE.ScalarComparison
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology
open DifferentialGeometry.RicciFlow.Extinction.Families

universe u

theorem upperRightDiniLE_const_iff {A x d : ℝ} :
    UpperRightDiniLE (fun _ : ℝ => A) x d ↔ 0 ≤ d :=
  DifferentialGeometry.Analysis.upperRightDiniLE_const_iff

theorem scalarComparisonHypotheses_const {c H A : ℝ} {E : Set ℝ}
    (hc : 0 < c) (hH : 0 < H) (hE : E.Finite) (hsub : E ⊆ Ioc 0 H)
    (hA : 8 * Real.pi * (H + c) / 3 ≤ A) :
    ScalarComparisonHypotheses c H E (fun _ : ℝ => A) where
  c_pos := hc
  horizon_pos := hH
  finite_events := hE
  events_subset := hsub
  nonneg := fun _ _ => by
    have hHc : 0 < H + c := by linarith
    have hpos : 0 < 8 * Real.pi * (H + c) / 3 := by positivity
    linarith
  continuous := fun _ _ _ => continuousWithinAt_const
  right_continuous := fun _ _ => continuousWithinAt_const
  incoming_jump := fun e he => by
    simp
  dini := fun t ht _ => by
    rw [upperRightDiniLE_const_iff]
    have htc : 0 < t + c := by linarith [ht.1]
    have h3 : 8 * Real.pi * (t + c) ≤ 3 * A := by
      have hA3 : 8 * Real.pi * (H + c) ≤ 3 * A := by linarith
      have hmono : 8 * Real.pi * (t + c) ≤ 8 * Real.pi * (H + c) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2.le]) (by positivity)
      linarith
    have h2 : 2 * Real.pi ≤ 3 * A / (4 * (t + c)) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (t + c))]
      linarith
    linarith

theorem not_scalarComparisonHypotheses_const_zero {c H : ℝ} (hH : 0 < H) :
    ¬ ScalarComparisonHypotheses c H (∅ : Set ℝ) (fun _ : ℝ => 0) := by
  intro h
  have hd := h.dini 0 ⟨le_rfl, hH⟩ (by simp)
  rw [upperRightDiniLE_const_iff] at hd
  simp only [mul_zero, zero_div, add_zero] at hd
  linarith [Real.pi_pos]

theorem exists_upperRightDiniLE_not_incomingJump :
    ∃ W : ℝ → ℝ, UpperRightDiniLE W 1 0 ∧
      ¬ ((W 1 : ℝ) : EReal) ≤
        liminf (fun s : ℝ => ((W s : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) :=
  DifferentialGeometry.Analysis.exists_upperRightDiniLE_not_le_liminf

theorem exists_incomingJump_not_upperRightDiniLE :
    ∃ W : ℝ → ℝ, (((W 1 : ℝ)) : EReal) ≤
        liminf (fun s : ℝ => ((W s : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) ∧
      ¬ UpperRightDiniLE W 1 0 :=
  DifferentialGeometry.Analysis.exists_le_liminf_not_upperRightDiniLE

end DifferentialGeometry.RicciFlow.Extinction.Width
