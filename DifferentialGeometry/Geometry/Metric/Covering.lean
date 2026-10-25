import Mathlib
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Scaling

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

theorem ball_subset_of_forall_not_mem_window_image_of_weight
    {E H K W U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [PseudoMetricSpace W]
    [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
    (g : SmoothRiemannianMetric I U) (Φ : K → W → U) (Q : K → ℝ)
    (hQ : ∀ b, 0 < Q b) (V : Set U) (weight : W → ℝ)
    (hweight : ∀ x p : W, weight x ≤ dist x p + weight p) (T δ : ℝ)
    (hpreimage : ∀ y : U, y ∉ V → ∃ b : K, ∃ p : W, weight p ≤ T ∧ Φ b p = y)
    (hcapture : ∀ b : K, ∀ p : W, weight p ≤ T →
      riemannianBallOf (scaleMetric (Q b) (hQ b) g) (Φ b p) δ ⊆
        (Φ b) '' {x : W | dist x p ≤ 1}) :
    ∀ (q : U) (r : ℝ), (∀ b : K, Real.sqrt (Q b) * r ≤ δ) →
      (∃ b : K, ∃ x : W, weight x ≤ T + 1 ∧ Φ b x = q) ∨
        riemannianBallOf g q r ⊆ V := by
  intro q r hscale
  classical
  by_cases hq : ∃ b : K, ∃ x : W, weight x ≤ T + 1 ∧ Φ b x = q
  · exact Or.inl hq
  right
  intro y hy
  by_contra hyold
  obtain ⟨b, p, hp, himage⟩ := hpreimage y hyold
  have hback : q ∈ riemannianBallOf g (Φ b p) r := by
    change riemannianEDistOf g (Φ b p) q < ENNReal.ofReal r
    rw [himage, riemannianEDistOf_comm]
    exact hy
  have hnormalized : q ∈ riemannianBallOf (scaleMetric (Q b) (hQ b) g) (Φ b p) δ := by
    apply riemannianBallOf_mono _ _ (hscale b)
    rwa [riemannianBallOf_scaleMetric]
  obtain ⟨x, hx, hxq⟩ := hcapture b p hp hnormalized
  apply hq
  refine ⟨b, x, ?_, hxq⟩
  change dist x p ≤ 1 at hx
  have hn : weight x ≤ dist x p + weight p := hweight x p
  calc
    weight x ≤ dist x p + weight p := hn
    _ ≤ 1 + T := add_le_add hx hp
    _ = T + 1 := add_comm _ _


theorem ball_subset_of_forall_not_mem_window_image
    {E H K W U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
    (g : SmoothRiemannianMetric I U) (Φ : K → W → U) (Q : K → ℝ)
    (hQ : ∀ b, 0 < Q b) (V : Set U) (T δ : ℝ)
    (hpreimage : ∀ y : U, y ∉ V → ∃ b : K, ∃ p : W, ‖p‖ ≤ T ∧ Φ b p = y)
    (hcapture : ∀ b : K, ∀ p : W, ‖p‖ ≤ T →
      riemannianBallOf (scaleMetric (Q b) (hQ b) g) (Φ b p) δ ⊆
        (Φ b) '' {x : W | dist x p ≤ 1}) :
    ∀ (q : U) (r : ℝ), (∀ b : K, Real.sqrt (Q b) * r ≤ δ) →
      (∃ b : K, ∃ x : W, ‖x‖ ≤ T + 1 ∧ Φ b x = q) ∨
        riemannianBallOf g q r ⊆ V := by
  exact ball_subset_of_forall_not_mem_window_image_of_weight
    g Φ Q hQ V (fun x : W => ‖x‖)
    (fun x p => by simpa [dist_eq_norm] using norm_le_norm_sub_add x p)
    T δ hpreimage hcapture

end DifferentialGeometry.Geometry.Metric
