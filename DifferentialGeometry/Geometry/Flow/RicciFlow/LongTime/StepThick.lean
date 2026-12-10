module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section


set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold
open scoped Manifold ContDiff ENNReal

universe u

namespace DifferentialGeometry.RicciFlow.LongTime

theorem step_thick {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) (wstar a : ℝ)
    (hthickW :
      ∃ (ε₀ R₀ T₀ : ℝ) (k₀ : ℕ), 0 < ε₀ ∧ ∃ hT₀ : 0 < T₀,
        ∀ (s : ℝ) (hs : T₀ ≤ s) (q : H.Carrier → (postStage F.observation s).Carrier) (R'' : ℝ),
          R₀ ≤ R'' →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ q (riemannianBallOf H.metric H.basepoint (4 * R'')) →
          (∀ k'' : ℕ, k'' ≤ k₀ → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R''),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ q k'' p < ε₀) →
          ∀ y ∈ riemannianBallOf H.metric H.basepoint (4 * R''), ∃ r : ℝ, 0 < r ∧
            CurvatureRadius.curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr (lt_of_lt_of_le hT₀ hs))
              (postMetric F.observation s)) (q y) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹
              (inv_pos.mpr (lt_of_lt_of_le hT₀ hs)) (postMetric F.observation s)) (q y) r) :
    ∃ (ε₀ R₀ T₀ : ℝ) (k₀ : ℕ), 0 < ε₀ ∧ 0 < T₀ ∧
      ∀ (t t₂ : ℝ) (ht : 0 < t), T₀ ≤ t → ∀ (R R' ε' : ℝ) (k' : ℕ), R₀ ≤ R' → ε' ≤ ε₀ →
      k₀ ≤ k' → R ≤ R' → a ≤ 4 * R' →
      ∀ f : (s : ℝ) → s ∈ Icc t t₂ → H.Carrier → (postStage F.observation s).Carrier,
        (∀ s (hs : s ∈ Icc t t₂),
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f s hs) (riemannianBallOf H.metric H.basepoint (4 * R')) ∧
          Set.InjOn (f s hs) (riemannianBallOf H.metric H.basepoint (4 * R')) ∧
          ∀ k'' : ℕ, k'' ≤ k' → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * R'),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation s) s⁻¹ (f s hs) k'' p < ε') →
      ∀ E : ℝ × H.Carrier → H.Carrier, (∀ μ, Function.Bijective (fun p => E (μ, p))) →
        (∀ μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * R) → E (μ, p) = p) →
        (∀ s (hs : s ∈ Icc t t₂) (μ : ℝ), ∀ y ∈ riemannianBallOf H.metric H.basepoint (a), ∃ r : ℝ, 0 < r ∧
            CurvatureRadius.curvatureRadius (scaleMetric s⁻¹ (inv_pos.mpr (lt_of_lt_of_le ht hs.1))
              (postMetric F.observation s)) (f s hs (E (μ, y))) = ENNReal.ofReal r ∧
            ENNReal.ofReal (wstar * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (scaleMetric s⁻¹
              (inv_pos.mpr (lt_of_lt_of_le ht hs.1)) (postMetric F.observation s))
              (f s hs (E (μ, y))) r) := by
  obtain ⟨ε₀, R₀, T₀, k₀, hε₀, hT₀, hth⟩ := hthickW
  refine ⟨ε₀, R₀, T₀, k₀, hε₀, hT₀,
    fun t t₂ ht hTt R R' ε' k' hR₀ hε' hk' hRR' ha f hf E hbij hsupp => ?_⟩
  intro s hs μ y hy
  have hmem : E (μ, y) ∈ riemannianBallOf H.metric H.basepoint (4 * R') := by
    by_cases hyB : y ∈ riemannianBallOf H.metric H.basepoint (4 * R)
    · have hin : E (μ, y) ∈ riemannianBallOf H.metric H.basepoint (4 * R) := by
        by_contra hn
        have h1 : E (μ, y) = y := (hbij μ).1 (hsupp μ (E (μ, y)) hn)
        exact hn (by rw [h1]; exact hyB)
      exact riemannianBallOf_mono H.metric H.basepoint (by linarith) hin
    · rw [hsupp μ y hyB]
      exact riemannianBallOf_mono H.metric H.basepoint ha hy
  obtain ⟨hsm, -, herr⟩ := hf s hs
  exact hth s (le_trans hTt hs.1) (f s hs) R' hR₀ hsm
    (fun k'' hk'' p hp => lt_of_lt_of_le (herr k'' (le_trans hk'' hk') p hp) hε') (E (μ, y)) hmem

end DifferentialGeometry.RicciFlow.LongTime
