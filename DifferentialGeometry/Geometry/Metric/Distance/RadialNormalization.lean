module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

theorem ball_subset_shell_of_dist_bounds {X : Type*} [PseudoMetricSpace X] {p q : X}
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

end DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

theorem centered_radial_normalization {X : Type*} [PseudoMetricSpace X] {p : X} {η : X → ℝ}
    {ε : ℝ} (hlip : ∀ x y, |(η x - dist x p) - (η y - dist y p)| ≤ ε * dist x y)
    (q : X) {lam : ℝ} (hlam : 0 < lam) :
    lam * (η q - η q) = 0 ∧ lam * dist p q - lam * dist p q = 0 ∧
      (∀ x y, |(lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
          (lam * (η y - η q) - (lam * dist p y - lam * dist p q))| ≤ ε * (lam * dist x y)) ∧
      (∀ x, |lam * (η x - η q) - (lam * dist p x - lam * dist p q)| ≤ ε * (lam * dist q x)) ∧
      ∀ x y, |lam * (η x - η q) - lam * (η y - η q)| ≤ (1 + ε) * (lam * dist x y) := by
  have hdiff (x y : X) : (lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
      (lam * (η y - η q) - (lam * dist p y - lam * dist p q)) =
      lam * ((η x - dist x p) - (η y - dist y p)) := by
    rw [dist_comm p x, dist_comm p y]
    ring
  have hmain (x y : X) : |(lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
      (lam * (η y - η q) - (lam * dist p y - lam * dist p q))| ≤ ε * (lam * dist x y) := by
    rw [hdiff, abs_mul, abs_of_pos hlam]
    have := hlip x y
    nlinarith
  refine ⟨by ring, by ring, hmain, fun x => ?_, fun x y => ?_⟩
  · have h := hmain x q
    simp only [sub_self, mul_zero, sub_zero] at h
    rwa [dist_comm x q] at h
  · have h := hmain x y
    have hu : |(lam * dist p x - lam * dist p q) - (lam * dist p y - lam * dist p q)| ≤
        lam * dist x y := by
      have e : (lam * dist p x - lam * dist p q) - (lam * dist p y - lam * dist p q) =
          lam * (dist p x - dist p y) := by ring
      rw [e, abs_mul, abs_of_pos hlam]
      have hd : |dist p x - dist p y| ≤ dist x y := by
        rw [dist_comm p x, dist_comm p y]
        exact abs_dist_sub_le x y p
      exact mul_le_mul_of_nonneg_left hd hlam.le
    have e2 : lam * (η x - η q) - lam * (η y - η q) =
        ((lam * (η x - η q) - (lam * dist p x - lam * dist p q)) -
          (lam * (η y - η q) - (lam * dist p y - lam * dist p q))) +
        ((lam * dist p x - lam * dist p q) - (lam * dist p y - lam * dist p q)) := by ring
    rw [e2]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε * (lam * dist x y) + lam * dist x y := add_le_add h hu
      _ = (1 + ε) * (lam * dist x y) := by ring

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
  have hsub := (ball_subset_shell_of_dist_bounds hq1 hq2 hlam).trans hW
  have hsmooth : ContDiff ℝ ∞ (fun t : ℝ => lam * (t - η q)) := by fun_prop
  exact hsmooth.contMDiff.comp_contMDiffOn (hη.mono hsub)

end DifferentialGeometry.Geometry.Collapse
