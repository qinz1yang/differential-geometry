module

public import DifferentialGeometry.Geometry.Metric.Convergence.ReferenceChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompGeometry
public import DifferentialGeometry.Topology.Manifold.Diffeomorph
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricImmersion
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.Convergence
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

end

end


set_option autoImplicit false

noncomputable section

open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_metricPullbackError_comp_lt (H : FiniteVolumeHyperbolicModel.{u}) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ)
        (f : H.Carrier → N) (e : H.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ H.Carrier) (R : ℝ),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (e '' riemannianBallOf H.metric H.basepoint R) →
        (∀ i : ℕ, i ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H H.metric 1 e i p ≤ δ) →
        (∀ i : ℕ, i ≤ k → ∀ q ∈ e '' riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H g' c f i q ≤ δ) →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint R, Geometry.Hyperbolic.ckErr H g' c (f ∘ e) k p < ε := by
  obtain ⟨δa, hδa, habs⟩ := Geometry.Metric.Convergence.ckComp_abstract (E := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) k
    (half_pos hε)
  refine ⟨min δa (1 / 2), lt_min hδa (by norm_num), ?_⟩
  intro N _ _ _ g' c f e R hf hE hF p hp
  let U : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint R, Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint R⟩
  have hlt : ∀ y ∈ e '' (U : Set H.Carrier), Geometry.Hyperbolic.ckErr H g' c f 0 y < 1 := by
    intro y hy
    exact lt_of_le_of_lt ((hF 0 (Nat.zero_le k) y hy).trans (min_le_right _ _))
      (by norm_num)
  have hc : 0 < c := (ckErr0_immersion H g' c f (e p) (hlt (e p) ⟨p, hp, rfl⟩)).1
  have hinj : ∀ y ∈ e '' (U : Set H.Carrier), Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) :=
    fun y hy => (ckErr0_immersion H g' c f y (hlt y hy)).2
  have habs' : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ k →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤
          min δa (1 / 2)) →
      (∀ x : U, ∀ q : ℕ, q ≤ k →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤
          min δa (1 / 2)) →
      ∀ x : U, ∀ q : ℕ, q ≤ k →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε / 2 :=
    fun A gHat gBase h1 h2 x q hq =>
      habs (N := U) isOpen_univ A gHat gBase
        (fun y _ r hr => (h1 y r hr).trans (min_le_left _ _))
        (fun y _ r hr => (h2 y r hr).trans (min_le_left _ _)) x (mem_univ x) q hq
  have := metricPullbackError_comp_le_of_diffeomorph H g' c hc f e U hf hinj habs' hE hF k le_rfl p hp
  linarith

end DifferentialGeometry.RicciFlow.LongTime
