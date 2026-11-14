module

public import DifferentialGeometry.Geometry.MinimalSurface.NeckDiskDistance
public import DifferentialGeometry.Geometry.Metric.CompactSourceDerivative

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

open DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.Geometry.MinimalSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

section Basic

variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : C(closedDisk, M))

omit [FiniteDimensional ℝ E] in
theorem diskEDist_le_sum {n : ℕ} {c : ℕ → ℂ} {z w : ℂ} (hz : c 0 = z) (hw : c n = w)
    (hc : ∀ i ≤ n, c i ∈ Metric.ball (0 : ℂ) 1) :
    diskEDist g q z w ≤ ∑ i ∈ Finset.range n, diskSegLength g q (c i) (c (i + 1)) :=
  DifferentialGeometry.Geometry.chainEDist_le_sum hz hw hc

omit [FiniteDimensional ℝ E] in
theorem diskEDist_self {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    diskEDist g q z z = 0 :=
  DifferentialGeometry.Geometry.chainEDist_self hz

omit [FiniteDimensional ℝ E] in
theorem diskEDist_le_seg {p p' : ℂ} (hp : p ∈ Metric.ball (0 : ℂ) 1)
    (hp' : p' ∈ Metric.ball (0 : ℂ) 1) :
    diskEDist g q p p' ≤ diskSegLength g q p p' :=
  DifferentialGeometry.Geometry.chainEDist_le_segment hp hp'

omit [FiniteDimensional ℝ E] in
theorem exists_chain_lt {z w : ℂ} {r : ℝ≥0∞} (h : diskEDist g q z w < r) :
    ∃ (n : ℕ) (c : ℕ → ℂ), c 0 = z ∧ c n = w ∧ (∀ i ≤ n, c i ∈ Metric.ball (0 : ℂ) 1) ∧
      ∑ i ∈ Finset.range n, diskSegLength g q (c i) (c (i + 1)) < r := by
  change DifferentialGeometry.Geometry.chainEDist (Metric.ball (0 : ℂ) 1)
    (diskSegLength g q) z w < r at h
  rw [DifferentialGeometry.Geometry.chainEDist_eq_iInf] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨n, c, hc, hlt⟩ := h
  exact ⟨n, c, hc.1, hc.2.1, hc.2.2, hlt⟩

omit [FiniteDimensional ℝ E] in
theorem diskEDist_le_append {n₁ n₂ : ℕ} {c₁ c₂ : ℕ → ℂ} {z w u : ℂ}
    (h1 : c₁ 0 = z ∧ c₁ n₁ = w ∧ ∀ i ≤ n₁, c₁ i ∈ Metric.ball (0 : ℂ) 1)
    (h2 : c₂ 0 = w ∧ c₂ n₂ = u ∧ ∀ i ≤ n₂, c₂ i ∈ Metric.ball (0 : ℂ) 1) :
    diskEDist g q z u ≤ ∑ i ∈ Finset.range n₁, diskSegLength g q (c₁ i) (c₁ (i + 1)) +
      ∑ i ∈ Finset.range n₂, diskSegLength g q (c₂ i) (c₂ (i + 1)) := by
  set c : ℕ → ℂ := fun i => if i ≤ n₁ then c₁ i else c₂ (i - n₁) with hcdef
  have hc1 : ∀ i ≤ n₁, c i = c₁ i := fun i hi => by simp [hcdef, hi]
  have hc2 : ∀ x, c (n₁ + x) = c₂ x := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp only [add_zero, hcdef, le_refl, ite_true]
      rw [h1.2.1, h2.1]
    · have : ¬ n₁ + x ≤ n₁ := by omega
      simp [hcdef, this]
  have hsum := diskEDist_le_sum g q (n := n₁ + n₂) (c := c) (z := z) (w := u)
    (by rw [hc1 0 (Nat.zero_le _)]; exact h1.1)
    (by rw [hc2 n₂]; exact h2.2.1)
    (by
      intro i hi
      by_cases h : i ≤ n₁
      · rw [hc1 i h]; exact h1.2.2 i h
      · have : i = n₁ + (i - n₁) := by omega
        rw [this, hc2]
        exact h2.2.2 _ (by omega))
  refine hsum.trans ?_
  rw [Finset.sum_range_add]
  apply add_le_add
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < n₁ := Finset.mem_range.mp hi
    rw [hc1 i hi'.le, hc1 (i + 1) hi']
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    rw [hc2 x, show n₁ + x + 1 = n₁ + (x + 1) by ring, hc2 (x + 1)]

omit [FiniteDimensional ℝ E] in
theorem diskEDist_triangle {z w u : ℂ} :
    diskEDist g q z u ≤ diskEDist g q z w + diskEDist g q w u :=
  DifferentialGeometry.Geometry.chainEDist_triangle

omit [FiniteDimensional ℝ E] in
theorem exists_diskSegLength_le {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := E) q)
    {a : ℂ} {ρ : ℝ} (hS : Metric.closedBall a ρ ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ C : ℝ≥0, ∀ p ∈ Metric.closedBall a ρ, ∀ p' ∈ Metric.closedBall a ρ,
      diskSegLength g q p p' ≤ (C : ℝ≥0∞) * (‖p' - p‖₊ : ℝ≥0∞) := by
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 (diskExtension q) (Metric.ball (0 : ℂ) 1) :=
    hq.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := exists_compact_source_mfderiv_bound g (V := ℂ) Metric.isOpen_ball hf
    (isCompact_closedBall a ρ) hS
  refine ⟨C, fun p hp p' hp' => ?_⟩
  unfold diskSegLength
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, riemannianCurveSpeed g
      (diskExtension q ∘ fun t : ℝ => p + t • (p' - p)) t ≤ ((C * ‖p' - p‖₊ : ℝ≥0) : ℝ) := by
    intro t ht
    have hmem : p + t • (p' - p) ∈ Metric.closedBall a ρ := by
      have h := (convex_closedBall a ρ) hp hp' (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have e : p + t • (p' - p) = (1 - t) • p + t • p' := by module
      rw [e]
      exact h
    have hvd : HasDerivAt (fun t : ℝ => p + t • (p' - p)) (p' - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (p' - p)).const_add p
    have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) (p + t • (p' - p)) :=
      (hf.contMDiffAt (Metric.isOpen_ball.mem_nhds (hS hmem))).mdifferentiableAt one_ne_zero
    have hs := riemannianCurveSpeed_comp (r := diskExtension q)
      (v := fun t : ℝ => p + t • (p' - p)) (t := t) g hmd hvd.differentiableAt
    rw [hs]
    refine (hC _ hmem (deriv (fun t : ℝ => p + t • (p' - p)) t)).trans ?_
    have hd : deriv (fun t : ℝ => p + t • (p' - p)) t = p' - p := hvd.deriv
    rw [hd]
    simp
  have h := riemannianCurveELength_le g hspeed
  simpa using h

omit [FiniteDimensional ℝ E] in
theorem exists_diskEDist_le {q : C(closedDisk, M)} (hq : DiskSmoothInterior (E := E) q)
    {a : ℂ} {ρ : ℝ} (hS : Metric.closedBall a ρ ⊆ Metric.ball (0 : ℂ) 1) :
    ∃ C : ℝ≥0, ∀ p ∈ Metric.closedBall a ρ, ∀ p' ∈ Metric.closedBall a ρ,
      diskEDist g q p p' ≤ (C : ℝ≥0∞) * (‖p' - p‖₊ : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := exists_diskSegLength_le g hq hS
  exact ⟨C, fun p hp p' hp' => (diskEDist_le_seg g q (hS hp) (hS hp')).trans (hC p hp p' hp')⟩

end Basic

end DifferentialGeometry.Geometry.MinimalSurface
