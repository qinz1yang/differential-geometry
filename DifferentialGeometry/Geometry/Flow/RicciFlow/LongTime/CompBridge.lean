module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompositionGeometry

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.CheegerGromovCompactness
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem ckErr_comp_bridge (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c) (f : H.Carrier → N)
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H.Carrier (∞ : WithTop ℕ∞))
    (U : Opens H.Carrier) (hU : (U : Set H.Carrier) ⊆ Φ.source)
    (hΦ : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ : H.Carrier → H.Carrier) y))
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f ((Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier)))
    (hinj : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    {δ ε : ℝ} {p : ℕ}
    (habs : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤ δ) →
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤ δ) →
      ∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε)
    (hE : ∀ q : ℕ, q ≤ p → ∀ x ∈ (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H H.metric 1 (Φ : H.Carrier → H.Carrier) q x ≤ δ)
    (hF : ∀ q : ℕ, q ≤ p → ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H g' c f q y ≤ δ) :
    ∀ q : ℕ, q ≤ p → ∀ x ∈ (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H g' c (f ∘ (Φ : H.Carrier → H.Carrier)) q x ≤ ε := by
  intro q hq x hx
  have he := contMDiffOn_partial H Φ U hU
  have hFe := contMDiffOn_comp_partial H Φ U hU f hf
  have hinjFe := mfderiv_inj_comp_partial H Φ U hU hΦ f hf hinj
  have h1 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      metricDerivNorm (I := 𝓡 3) r
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU) (H.metric.restrictOpen (partialImage Φ U hU)))
        (H.metric.restrictOpen U) (H.metric.restrictOpen U) y ≤ δ := by
    intro y r hr
    rw [← pullbackRestrict_self_eq_local H Φ U hU he hΦ,
      ← metricPullbackError_eq_metricDerivNorm H H.metric 1 one_pos (Φ : H.Carrier → H.Carrier) U he hΦ
        r y]
    exact hE r hr y y.2
  have h2 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      metricDerivNorm (I := 𝓡 3) r
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU)
          (pullbackRestrict H (scaleMetric (I := 𝓡 3) c hc g') f (partialImage Φ U hU)
            hf hinj))
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU) (H.metric.restrictOpen (partialImage Φ U hU)))
        (localPullbackMetric Φ U hU (partialImage Φ U hU)
          (subset_partialImage H Φ U hU) (H.metric.restrictOpen (partialImage Φ U hU)))
        y ≤ δ := by
    intro y r hr
    rw [metricDerivNorm_localPullback Φ U hU (partialImage Φ U hU)
      (subset_partialImage H Φ U hU) _ _ _ r y,
      ← metricPullbackError_eq_metricDerivNorm H g' c hc f (partialImage Φ U hU) hf hinj r
        ⟨Φ y, y, y.2, rfl⟩]
    exact hF r hr (Φ y) ⟨y, y.2, rfl⟩
  have key := habs _ _ _ h1 h2 ⟨x, hx⟩ q hq
  rw [metricPullbackError_eq_metricDerivNorm H g' c hc (f ∘ (Φ : H.Carrier → H.Carrier)) U hFe hinjFe q
      ⟨x, hx⟩,
    pullbackRestrict_comp_eq_local H (scaleMetric (I := 𝓡 3) c hc g') f Φ U hU hΦ hf hinj]
  exact key

end DifferentialGeometry.RicciFlow.LongTime
