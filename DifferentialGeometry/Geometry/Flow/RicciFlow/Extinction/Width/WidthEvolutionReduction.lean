import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.WidthDeformation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedWidthDini
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.HistoryWidthJumpComparison

noncomputable section

open Set Filter
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology
open DifferentialGeometry.RicciFlow.Extinction.Families

universe u

theorem upperRightDiniLE_const_iff {A x d : ℝ} :
    UpperRightDiniLE (fun _ : ℝ => A) x d ↔ 0 ≤ d := by
  constructor
  · intro h
    by_contra hlt
    simp only [not_le] at hlt
    have hε : 0 < -d / 2 := by linarith
    obtain ⟨y, hy⟩ := (h (-d / 2) hε).exists
    rw [slope_def_field, sub_self, zero_div] at hy
    linarith
  · intro hd ε hε
    filter_upwards with y
    rw [slope_def_field, sub_self, zero_div]
    linarith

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
        liminf (fun s : ℝ => ((W s : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) := by
  refine ⟨fun t => if (1 : ℝ) ≤ t then 1 else 0, ?_, ?_⟩
  · intro ε hε
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h0 : (if (1 : ℝ) ≤ y then (1 : ℝ) else 0) = 1 := ite_eq_left (le_of_lt hy)
    have h1 : (if (1 : ℝ) ≤ (1 : ℝ) then (1 : ℝ) else 0) = 1 := ite_eq_left le_rfl
    rw [slope_def_field, h0, h1, sub_self, zero_div]
    linarith
  · intro hj
    have hconst : (fun s : ℝ => (((fun t : ℝ => if (1 : ℝ) ≤ t then (1 : ℝ) else 0) s
        : ℝ) : EReal)) =ᶠ[𝓝[<] (1 : ℝ)] fun _ => (((0 : ℝ)) : EReal) := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      have hs1 : ¬ ((1 : ℝ) ≤ s) := not_le.mpr hs.2
      simp [hs1]
    rw [Filter.liminf_congr hconst, liminf_const] at hj
    have h1 : (((fun t : ℝ => if (1 : ℝ) ≤ t then (1 : ℝ) else 0) 1 : ℝ) : EReal) =
        (((1 : ℝ)) : EReal) := by simp
    rw [h1, EReal.coe_le_coe_iff] at hj
    norm_num at hj

theorem exists_incomingJump_not_upperRightDiniLE :
    ∃ W : ℝ → ℝ, (((W 1 : ℝ)) : EReal) ≤
        liminf (fun s : ℝ => ((W s : ℝ) : EReal)) (𝓝[<] (1 : ℝ)) ∧
      ¬ UpperRightDiniLE W 1 0 := by
  refine ⟨fun t : ℝ => t, ?_, ?_⟩
  · have h : Tendsto (fun s : ℝ => ((s : ℝ) : EReal)) (𝓝[<] (1 : ℝ))
        (𝓝 (((1 : ℝ)) : EReal)) :=
      EReal.tendsto_coe.mpr ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [h.liminf_eq]
  · intro hd
    obtain ⟨y, hy, hygt⟩ := ((hd (1 / 2) (by norm_num)).and self_mem_nhdsWithin).exists
    have hyne : y ≠ 1 := ne_of_gt hygt
    have hslope : slope (fun t : ℝ => t) 1 y = 1 := by
      rw [slope_def_field]
      exact div_self (sub_ne_zero.mpr hyne)
    rw [hslope] at hy
    norm_num at hy

end DifferentialGeometry.RicciFlow.Extinction.Width
