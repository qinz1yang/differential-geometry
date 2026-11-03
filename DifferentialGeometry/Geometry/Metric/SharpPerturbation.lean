module

public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Metric

theorem norm_sharp_sub_sharp_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g gRef : V →L[ℝ] V →L[ℝ] ℝ)
    (hgrpos : ∀ v : V, v ≠ 0 → 0 < gRef v v)
    (sharpG sharpRef : (V →ₗ[ℝ] ℝ) → V)
    (hsharpG : ∀ (α : V →ₗ[ℝ] ℝ) (v : V), g (sharpG α) v = α v)
    (hsharpRef : ∀ (β : V →ₗ[ℝ] ℝ) (v : V), gRef (sharpRef β) v = β v)
    (alpha beta : V →ₗ[ℝ] ℝ) {δ η : ℝ} (hδ : δ < 1) (hη : 0 ≤ η)
    (hmetric : ∀ v w : V,
      |g v w - gRef v w| ≤ δ * Real.sqrt (gRef v v) * Real.sqrt (gRef w w))
    (hcovector : ∀ v : V, |alpha v - beta v| ≤ η * Real.sqrt (gRef v v)) :
    Real.sqrt (gRef (sharpG alpha - sharpRef beta) (sharpG alpha - sharpRef beta)) ≤
      (η + δ * Real.sqrt (gRef (sharpRef beta) (sharpRef beta))) / (1 - δ) := by
  let b := sharpRef beta
  let d := sharpG alpha - b
  let D := Real.sqrt (gRef d d)
  let B := Real.sqrt (gRef b b)
  have hpos : 0 < 1 - δ := by linarith
  have hnn (v : V) : 0 ≤ gRef v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (hgrpos v hv).le
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hDs : D ^ 2 = gRef d d := Real.sq_sqrt (hnn d)
  have heq : g d d = alpha d - beta d + gRef b d - g b d := by
    change g (sharpG alpha - b) d = _
    rw [map_sub g, sub_apply]
    rw [show g (sharpG alpha) d = alpha d from hsharpG alpha d]
    rw [show gRef b d = beta d from hsharpRef beta d]
    ring
  have hu : g d d ≤ (η + δ * B) * D := by
    rw [heq]
    have hm := (abs_le.mp (hmetric b d)).1
    have hc := (abs_le.mp (hcovector d)).2
    change -(δ * B * D) ≤ g b d - gRef b d at hm
    change alpha d - beta d ≤ η * D at hc
    nlinarith
  have hl : (1 - δ) * D ^ 2 ≤ g d d := by
    have h := (abs_le.mp (hmetric d d)).1
    change -(δ * D * D) ≤ g d d - gRef d d at h
    rw [← hDs] at h
    nlinarith
  change D ≤ (η + δ * B) / (1 - δ)
  by_cases hz : D = 0
  · rw [hz]
    apply div_nonneg _ hpos.le
    by_cases hB0 : B = 0
    · rw [hB0, mul_zero, add_zero]
      exact hη
    · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hdelta : 0 ≤ δ := by
        have hnnprod : 0 ≤ δ * B * B :=
          (abs_nonneg (g b b - gRef b b)).trans (hmetric b b)
        have hB2 : 0 < B * B := mul_pos hBpos hBpos
        rw [mul_assoc] at hnnprod
        exact (mul_nonneg_iff_of_pos_right hB2).mp hnnprod
      exact add_nonneg hη (mul_nonneg hdelta hB)
  · have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hz)
    have he : (1 - δ) * D ≤ η + δ * B := by
      apply (mul_le_mul_iff_of_pos_right hDpos).mp
      nlinarith [hl.trans hu]
    rw [le_div_iff₀ hpos]
    nlinarith

theorem metricSharp_difference_bound
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    (g gRef : SmoothRiemannianMetric I M) (x : M)
    (α : TangentSpace I x →ₗ[ℝ] ℝ) (δ : ℝ) (hδ : δ < 1)
    (hsmall : metricDerivNorm (I := I) 0 g gRef gRef x ≤ δ) :
    let a := metricSharp gRef x α
    let d := metricSharp g x α - a
    Real.sqrt (gRef.inner x d d) ≤
      δ / (1 - δ) * Real.sqrt (gRef.inner x a a) := by
  dsimp only
  have hbound (v w : TangentSpace I x) :
      |g.inner x v w - gRef.inner x v w| ≤
        δ * Real.sqrt (gRef.inner x v v) * Real.sqrt (gRef.inner x w w) := by
    apply (metricDifference_abs_le g gRef gRef x v w).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h := norm_sharp_sub_sharp_le (g.inner x) (gRef.inner x)
    (fun v hv => gRef.pos x v hv)
    (metricSharp g x) (metricSharp gRef x)
    (fun a v => inner_metricSharp g x a v)
    (fun b v => inner_metricSharp gRef x b v)
    α α hδ (le_refl 0) hbound (fun v => by simp)
  calc
    Real.sqrt (gRef.inner x (metricSharp g x α - metricSharp gRef x α)
        (metricSharp g x α - metricSharp gRef x α)) ≤
        (0 + δ * Real.sqrt (gRef.inner x (metricSharp gRef x α)
          (metricSharp gRef x α))) / (1 - δ) := h
    _ = δ / (1 - δ) * Real.sqrt (gRef.inner x (metricSharp gRef x α)
          (metricSharp gRef x α)) := by ring

end DifferentialGeometry.Geometry.Metric
