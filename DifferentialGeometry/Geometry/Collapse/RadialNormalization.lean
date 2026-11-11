module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

theorem ball_subset_buffer_of_shell {X : Type*} [PseudoMetricSpace X] {p q : X}
    (hq1 : 1 / 10 ≤ dist p q) (hq2 : dist p q ≤ 10) {lam : ℝ} (hlam : 80 ≤ lam) :
    ball q lam⁻¹ ⊆ {x | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} := by
  intro x hx
  have hx' : dist x q < lam⁻¹ := hx
  have hinv : lam⁻¹ ≤ 1 / 80 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam
  have h1 := dist_triangle x q p
  have h2 := dist_triangle q x p
  rw [dist_comm q p] at h1
  rw [dist_comm q x, dist_comm q p] at h2
  exact ⟨by linarith, by linarith⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem contMDiffOn_centered_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M]
    [ConnectedSpace M] (g : SmoothRiemannianMetric I M) (p : M) {η : M → ℝ} {W : Set M}
    (hW : letI := inducedMetricSpace g; {x | 3 / 40 ≤ dist x p ∧ dist x p ≤ 11} ⊆ W)
    (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W) (q : M)
    (hq1 : letI := inducedMetricSpace g; 1 / 10 ≤ dist p q)
    (hq2 : letI := inducedMetricSpace g; dist p q ≤ 10) {lam : ℝ} (hlam : 80 ≤ lam) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => lam * (η x - η q))
      (riemannianBallOf (scaleMetric (lam ^ 2) (by positivity) g) q 1) := by
  let := inducedMetricSpace g
  have hlampos : 0 < lam := by linarith
  have hball : riemannianBallOf (scaleMetric (lam ^ 2) (by positivity) g) q 1 = ball q lam⁻¹ := by
    have h := riemannianBallOf_scaleMetric (lam ^ 2) (by positivity) g q lam⁻¹
    rw [Real.sqrt_sq hlampos.le, mul_inv_cancel₀ hlampos.ne'] at h
    rw [h, inducedMetricSpace_ball g]
  rw [hball]
  have hsub := (ball_subset_buffer_of_shell hq1 hq2 hlam).trans hW
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ => lam * (t - η q)) := by fun_prop
  exact hsmooth.contMDiff.comp_contMDiffOn (hη.mono hsub)

end DifferentialGeometry.Geometry.Collapse
