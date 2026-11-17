module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompGeometry
public import DifferentialGeometry.Topology.Manifold.Diffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.CheegerGromovCompactness
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem metricPullbackError_comp_le_of_diffeomorph (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c) (f : H.Carrier → N)
    (e : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier) (U : Opens H.Carrier)
    (hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (e '' (U : Set H.Carrier)))
    (hinj : ∀ y ∈ e '' (U : Set H.Carrier), Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    {δ ε : ℝ} {p : ℕ}
    (habs : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤ δ) →
      (∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤ δ) →
      ∀ x : U, ∀ q : ℕ, q ≤ p → metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε)
    (hE : ∀ q : ℕ, q ≤ p → ∀ x ∈ (U : Set H.Carrier), Geometry.Hyperbolic.ckErr H H.metric 1 e q x ≤ δ)
    (hF : ∀ q : ℕ, q ≤ p → ∀ y ∈ e '' (U : Set H.Carrier), Geometry.Hyperbolic.ckErr H g' c f q y ≤ δ) :
    ∀ q : ℕ, q ≤ p → ∀ x ∈ (U : Set H.Carrier), Geometry.Hyperbolic.ckErr H g' c (f ∘ e) q x ≤ ε := by
  intro q hq x hx
  have he : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (e : H.Carrier → H.Carrier) U :=
    e.contMDiff.contMDiffOn
  have hinje : ∀ y ∈ (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (e : H.Carrier → H.Carrier) y) :=
    fun y _ => Diffeomorph.injective_mfderiv e y
  have hFe := Diffeomorph.contMDiffOn_comp e U f hf
  have hinjFe := Diffeomorph.injective_mfderiv_comp e U f hf hinj
  have h1 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      metricDerivNorm (I := 𝓡 3) r
        (Geometry.Metric.Convergence.fixedDomainPullbackMetric e U (diffImage H e U) (subset_diffImage H e U)
          (H.metric.restrictOpen (diffImage H e U)))
        (H.metric.restrictOpen U) (H.metric.restrictOpen U) y ≤ δ := by
    intro y r hr
    rw [← pullbackRestrict_self_eq_fixed H e U he hinje,
      ← metricPullbackError_eq_metricDerivNorm H H.metric 1 one_pos e U he hinje r y]
    exact hE r hr y y.2
  have h2 : ∀ y : U, ∀ r : ℕ, r ≤ p →
      metricDerivNorm (I := 𝓡 3) r
        (Geometry.Metric.Convergence.fixedDomainPullbackMetric e U (diffImage H e U) (subset_diffImage H e U)
          (pullbackRestrict H (scaleMetric (I := 𝓡 3) c hc g') f (diffImage H e U) hf hinj))
        (Geometry.Metric.Convergence.fixedDomainPullbackMetric e U (diffImage H e U) (subset_diffImage H e U)
          (H.metric.restrictOpen (diffImage H e U)))
        (Geometry.Metric.Convergence.fixedDomainPullbackMetric e U (diffImage H e U) (subset_diffImage H e U)
          (H.metric.restrictOpen (diffImage H e U))) y ≤ δ := by
    intro y r hr
    rw [Geometry.Metric.Convergence.metricDerivNorm_fixedDomainPullback e U (diffImage H e U)
      (subset_diffImage H e U) _ _ _ r y,
      ← metricPullbackError_eq_metricDerivNorm H g' c hc f (diffImage H e U) hf hinj r
        ⟨e y, y, y.2, rfl⟩]
    exact hF r hr (e y) ⟨y, y.2, rfl⟩
  have key := habs _ _ _ h1 h2 ⟨x, hx⟩ q hq
  rw [metricPullbackError_eq_metricDerivNorm H g' c hc (f ∘ e) U hFe hinjFe q ⟨x, hx⟩,
    pullbackRestrict_comp_eq_fixed H (scaleMetric (I := 𝓡 3) c hc g') f e U hf hinj]
  exact key

end DifferentialGeometry.RicciFlow.LongTime
