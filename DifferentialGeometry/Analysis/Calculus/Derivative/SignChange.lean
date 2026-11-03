module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_sign_halfline_of_simple_zero
    {g : ℝ → ℝ} {t₀ : ℝ} (hg : ContDiffAt ℝ 1 g t₀) (h0 : g t₀ = 0)
    (hne : deriv g t₀ ≠ 0) :
    ∃ σ δ : ℝ, σ * σ = 1 ∧ 0 < δ ∧
      ∀ t ∈ Set.Ioo (-δ) δ, (0 ≤ g (t₀ + σ * t) ↔ 0 ≤ t) := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu
  have hgu' : ContDiffOn ℝ 1 g (Metric.ball t₀ ε) := hgu.mono hball
  have hgc : ContinuousOn g (Metric.ball t₀ ε) := hgu'.continuousOn
  have hdc : ContinuousOn (deriv g) (Metric.ball t₀ ε) :=
    hgu'.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hset : Metric.ball t₀ ε ∩ deriv g ⁻¹' Iio 0 ∈ 𝓝 t₀ :=
      (hdc.isOpen_inter_preimage Metric.isOpen_ball isOpen_Iio).mem_nhds
        ⟨Metric.mem_ball_self hε, hneg⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hset
    have hsub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ ε ∩ deriv g ⁻¹' Iio 0 := by
      intro t ht
      exact hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith only [ht.1, ht.2])
    have hanti : StrictAntiOn g (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (hgc.mono fun t ht => (hsub ht).1) ?_
      intro t ht
      rw [interior_Ioo] at ht
      exact (hsub ht).2
    refine ⟨-1, δ, by norm_num, hδ, fun t ht => ?_⟩
    have hmem : t₀ + -1 * t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    have hmem₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [hδ], by linarith only [hδ]⟩
    have hle := hanti.le_iff_ge hmem₀ hmem
    rw [h0] at hle
    rw [hle]
    constructor <;> intro h <;> linarith only [h]
  · have hset : Metric.ball t₀ ε ∩ deriv g ⁻¹' Ioi 0 ∈ 𝓝 t₀ :=
      (hdc.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi).mem_nhds
        ⟨Metric.mem_ball_self hε, hpos⟩
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hset
    have hsub : Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ Metric.ball t₀ ε ∩ deriv g ⁻¹' Ioi 0 := by
      intro t ht
      exact hδsub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith only [ht.1, ht.2])
    have hmono : StrictMonoOn g (Set.Ioo (t₀ - δ) (t₀ + δ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hgc.mono fun t ht => (hsub ht).1) ?_
      intro t ht
      rw [interior_Ioo] at ht
      exact (hsub ht).2
    refine ⟨1, δ, by norm_num, hδ, fun t ht => ?_⟩
    have hmem : t₀ + 1 * t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
    have hmem₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) :=
      ⟨by linarith only [hδ], by linarith only [hδ]⟩
    have hle := hmono.le_iff_le hmem₀ hmem
    rw [h0] at hle
    rw [hle]
    constructor <;> intro h <;> linarith only [h]

end DifferentialGeometry.Analysis
