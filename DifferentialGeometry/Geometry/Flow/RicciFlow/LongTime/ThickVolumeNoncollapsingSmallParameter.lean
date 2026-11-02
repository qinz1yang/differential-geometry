import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SingleTimeHLow
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

theorem thick_volume_noncollapsing_of_small_parameter {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) (a : ℝ) :
    ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ wstar : ℝ, wstar ≤ w₁ →
      ∃ (ε₀ R₀ T₀ : ℝ) (k₀ : ℕ), 0 < ε₀ ∧ ∃ hT₀ : 0 < T₀,
        ∀ (s : ℝ) (hs : T₀ ≤ s) (q : H.Carrier → (postStage F.observation s).Carrier) (R'' : ℝ),
          R₀ ≤ R'' →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
          Set.InjOn q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
          (∀ k'' : ℕ, k'' ≤ k₀ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
            metricPullbackError H (postMetric F.observation s) s⁻¹ q k'' p < ε₀) →
          ∀ y ∈ riemannianBallOf H.metric H.basepoint (a + 1), ∃ r : ℝ, 0 < r ∧
            curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr (lt_of_lt_of_le hT₀ hs))
              (postMetric F.observation s)) (q y) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ ballVolume (scaleMetric s⁻¹
              (inv_pos.mpr (lt_of_lt_of_le hT₀ hs)) (postMetric F.observation s)) (q y) r := by
  set N : ℝ := max 10000 (|a| + 1) with hN
  have hN1 : (10000 : ℝ) ≤ N := le_max_left _ _
  have hNa : a + 1 ≤ N :=
    (by have := le_abs_self a; linarith : a + 1 ≤ |a| + 1).trans (le_max_right _ _)
  have hNpos : 0 < N := by linarith
  obtain ⟨w, hw, hlow⟩ := hlow_single F H (a + 1)
  refine ⟨w, hw, fun wstar hws => ⟨N⁻¹, N, 1, 2, inv_pos.mpr hNpos, one_pos,
    fun s hs q R'' hR'' hsm hinj hck y hy => ?_⟩⟩
  have hδ : 0 < N⁻¹ := inv_pos.mpr hNpos
  have hδ1 : N⁻¹ ≤ 1 / 10000 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hN1
  have hsub : riemannianBallOf H.metric H.basepoint (2 * (N⁻¹)⁻¹) ⊆
      riemannianBallOf H.metric H.basepoint (4 * R'') :=
    riemannianBallOf_mono _ _ (by rw [inv_inv]; linarith)
  obtain ⟨r, hr, hcr, hvol⟩ := hlow N⁻¹ hδ hδ1 (by rw [inv_inv]; exact hNa) s
    (lt_of_lt_of_le one_pos hs) q (hsm.mono hsub) (hinj.mono hsub)
    (fun k hk p hp => hck k hk p (hsub hp)) y hy
  refine ⟨r, hr, hcr, le_trans (ENNReal.ofReal_le_ofReal ?_) hvol⟩
  exact mul_le_mul_of_nonneg_right hws (by positivity)

end DifferentialGeometry.RicciFlow.LongTime
