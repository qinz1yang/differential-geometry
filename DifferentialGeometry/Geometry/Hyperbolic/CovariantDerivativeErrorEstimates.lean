module

public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError

public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u v

theorem covariantDerivative_comparison_pointwise
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H'.Carrier ∞)
    (f : H.Carrier → H'.Carrier) (hΦf : (Φ : H.Carrier → H'.Carrier) = f) (a : ℕ)
    (x : (⟨Φ.source, Φ.open_source⟩ : Opens H.Carrier)) :
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm a
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ
        ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl H'.metric)
      (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩)
      (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩) x =
    ckErr H H'.metric 1 f a (x : H.Carrier) := by
  let A : (p : H.Carrier) → TensorField.Tensor0SSpace 2 (𝓡 3) p := fun p =>
    ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) p) ℝ).symm.toContinuousLinearMap.comp
      ((1 : ℝ) • localPullInner H'.metric f p - H.metric.inner p)).uncurryLeft
  have hA : ∀ (y : (⟨Φ.source, Φ.open_source⟩ : Opens H.Carrier))
      (v : Fin 2 → TangentSpace (𝓡 3) y),
      (metricTensorField (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ
          ⟨Φ.source, Φ.open_source⟩ Set.Subset.rfl H'.metric) -
        metricTensorField (H.metric.restrictOpen ⟨Φ.source, Φ.open_source⟩)) y v =
        A (y : H.Carrier) v := by
    intro y v
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, TensorField.Tensor0SSpace.sub_apply,
      metricTensorField_apply, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    change _ = (((1 : ℝ) • localPullInner H'.metric f (y : H.Carrier) -
      H.metric.inner (y : H.Carrier) : TangentSpace (𝓡 3) (y : H.Carrier) →L[ℝ]
        TangentSpace (𝓡 3) (y : H.Carrier) →L[ℝ] ℝ) (v 0)) (v 1)
    rw [← hΦf]
    simp only [one_smul]
    rfl
  exact DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricDerivNorm_eq_raw_on_open H.metric
    ⟨Φ.source, Φ.open_source⟩ _ A hA a x

theorem covariantDerivative_comparison_chain
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H'.Carrier ∞)
    (f : H.Carrier → H'.Carrier) (hΦf : (Φ : H.Carrier → H'.Carrier) = f)
    (K : Set H.Carrier) (N : ℕ) (ε : ℕ → ℝ)
    (herr : ∀ a : ℕ, a ≤ N → ∀ p ∈ K, ckErr H H'.metric 1 f a p ≤ ε a) :
    DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.metricCkErrorOn Φ K N H.metric H'.metric ≤
      ∑ a ∈ Finset.range (N + 1), ENNReal.ofReal (((a.factorial : ℝ))⁻¹ * ε a) := by
  apply DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.metricCkErrorOn_le_sum_of_metricDerivErrorOn_le Φ
  intro a ha
  dsimp only [DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.metricDerivErrorOn]
  refine iSup₂_le fun x hx => ?_
  rw [covariantDerivative_comparison_pointwise H H' Φ f hΦf a x]
  exact ENNReal.ofReal_le_ofReal (herr a ha (x : H.Carrier) hx)

theorem isMetricApproximationOn_of_ckErr_chain
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H'.Carrier ∞)
    (f : H.Carrier → H'.Carrier) (hΦf : (Φ : H.Carrier → H'.Carrier) = f)
    (K : Set H.Carrier) (hK : K ⊆ Φ.source) (N : ℕ) (ε : ℕ → ℝ) {ξ : ℝ}
    (hε0 : ∀ a : ℕ, a ≤ N → 0 ≤ ε a)
    (hsum : ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹ * ε a < ξ)
    (herr : ∀ a : ℕ, a ≤ N → ∀ p ∈ K, ckErr H H'.metric 1 f a p ≤ ε a) :
    DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn Φ K N ξ
      H.metric H'.metric := by
  apply DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn_of_metricCkErrorOn_le
    Φ hK hε0 hsum
  intro a ha
  dsimp only [DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.metricDerivErrorOn]
  refine iSup₂_le fun x hx => ?_
  rw [covariantDerivative_comparison_pointwise H H' Φ f hΦf a x]
  exact ENNReal.ofReal_le_ofReal (herr a ha (x : H.Carrier) hx)

theorem isMetricApproximationOnBall_of_ckErr_chain
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v}) (o : H.Carrier)
    {r ξ : ℝ} (hr : 0 < r) (N : ℕ) (ε : ℕ → ℝ)
    (hε0 : ∀ a : ℕ, a ≤ N → 0 ≤ ε a)
    (hsum : ∑ a ∈ Finset.range (N + 1), ((a.factorial : ℝ))⁻¹ * ε a < ξ)
    (U : Opens H.Carrier) (f : H.Carrier → H'.Carrier)
    (hball : riemannianClosedBallOf H.metric o r ⊆ U)
    (hcm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hemb : _root_.Manifold.IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : U => f x))
    (herr : ∀ a : ℕ, a ≤ N → ∀ p ∈ riemannianClosedBallOf H.metric o r,
      ckErr H H'.metric 1 f a p ≤ ε a) :
    isMetricApproximationOnBall (fun y : (U : Set H.Carrier) => f y) H.metric H'.metric o r N
      ξ := by
  have : Nonempty H.Carrier := ⟨o⟩
  obtain ⟨Φ, hsrc, -, hΦf⟩ :=
    DifferentialGeometry.Topology.Manifold.partialDiffeomorph_of_open_smooth_embedding
      U f hcm hemb
  have hKsrc : riemannianClosedBallOf H.metric o r ⊆ Φ.source := hsrc ▸ hball
  exact ⟨hr, hball, Φ, isMetricApproximationOn_of_ckErr_chain H H' Φ f hΦf _ hKsrc N ε hε0
    hsum herr, fun y _ => congrFun hΦf y⟩

theorem ckErr_le_of_isMetricApproximationOn
    (H : FiniteVolumeHyperbolicModel.{u}) (H' : FiniteVolumeHyperbolicModel.{v})
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) H.Carrier H'.Carrier ∞)
    (f : H.Carrier → H'.Carrier) (hΦf : (Φ : H.Carrier → H'.Carrier) = f)
    (K : Set H.Carrier) (N : ℕ) {ξ : ℝ}
    (h : DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn Φ K N ξ
      H.metric H'.metric)
    (a : ℕ) (ha : a ≤ N) (p : H.Carrier) (hp : p ∈ K) :
    ckErr H H'.metric 1 f a p ≤ (a.factorial : ℝ) * ξ := by
  have hle :=
    DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.metricDerivNorm_le_factorial_mul_of_isMetricApproximationOn
      (Φ := Φ) (K := K) (k := N) (ξ := ξ) (g := H.metric) (h := H'.metric) h a ha hp
  simpa only [covariantDerivative_comparison_pointwise H H' Φ f hΦf a
    ⟨p, h.1 hp⟩] using hle

end DifferentialGeometry.Geometry.Hyperbolic
