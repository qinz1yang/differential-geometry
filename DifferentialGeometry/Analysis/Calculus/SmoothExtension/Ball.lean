module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

@[expose] public section

noncomputable section

open Set
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_compactSupport_eq_near_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : E) R)) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ z ∈ Metric.closedBall (0 : E) r, F =ᶠ[𝓝 z] f := by
  have hr' : max r 0 = r := max_eq_left hr
  obtain ⟨F, hF, hFc, hFeq⟩ :=
    exists_contDiff_compactSupport_extension_on_isCompact
      (isCompact_closedBall (0 : E) (max r 0)) Metric.isOpen_ball
      (by rw [hr']; exact Metric.closedBall_subset_ball hrR) hf
  rw [hr'] at hFeq
  exact ⟨F, hF, hFc, fun z hz => hFeq.filter_mono (nhds_le_nhdsSet hz)⟩

theorem exists_contDiff_nonneg_compactSupport_eq_near_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : E) R))
    (hn : ∀ z ∈ Metric.ball (0 : E) R, 0 ≤ f z) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ z, 0 ≤ F z) ∧
      ∀ z ∈ Metric.closedBall (0 : E) r, F =ᶠ[𝓝 z] f := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  obtain ⟨t, hrt, hts⟩ := exists_between hrs
  obtain ⟨G, hG, _, heq⟩ :=
    exists_contDiff_compactSupport_eq_near_closedBall (hr.trans hrs.le) hsR hf
  let b : ContDiffBump (0 : E) := ⟨t, s, hr.trans_lt hrt, hts⟩
  refine ⟨fun z => b z * G z, b.contDiff.mul hG, b.hasCompactSupport.mul_right, ?_, ?_⟩
  · intro z
    change 0 ≤ b z * G z
    by_cases hz : z ∈ Metric.closedBall (0 : E) s
    · rw [(heq z hz).eq_of_nhds]
      exact mul_nonneg b.nonneg (hn z (Metric.closedBall_subset_ball hsR hz))
    · have hz' : z ∉ tsupport b := by simpa only [b.tsupport_eq] using hz
      rw [image_eq_zero_of_notMem_tsupport hz', zero_mul]
  · intro z hz
    have hzt : z ∈ Metric.ball (0 : E) t := Metric.closedBall_subset_ball hrt hz
    filter_upwards [b.eventuallyEq_one_of_mem_ball hzt,
      heq z (Metric.closedBall_subset_closedBall hrs.le hz)] with q hbq hGq
    simp only [hbq, hGq, Pi.one_apply, one_mul]

end DifferentialGeometry.Analysis
