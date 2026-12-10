module

public import DifferentialGeometry.Geometry.Hyperbolic.CkErrNaturalitySource
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricError
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Gluing

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Bridge

variable (H : FiniteVolumeHyperbolicModel.{u}) {N : Type u} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
theorem immersion_restrict_inj (f : H.Carrier → N) (U : Opens H.Carrier)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) (z : U) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun w : U => f w) z) := by
  intro v w hvw
  exact hinj z z.property
    ((Geometry.Metric.Pullback.mfderiv_comp_val f U hF z v).symm.trans (hvw.trans (Geometry.Metric.Pullback.mfderiv_comp_val f U hF z w)))

def pullbackRestrict (g : SmoothRiemannianMetric (𝓡 3) N) (f : H.Carrier → N)
    (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) :
    SmoothRiemannianMetric (𝓡 3) U :=
  g.pullbackOfImmersion (I := 𝓡 3) (fun z : U => f z) (Geometry.Metric.Pullback.contMDiff_restrict f U hF)
    (immersion_restrict_inj H f U hF hinj)

theorem pullbackRestrict_scale (g : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ) (hc : 0 < c)
    (f : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) :
    pullbackRestrict H (scaleMetric c hc g) f U hF hinj =
      scaleMetric c hc (pullbackRestrict H g f U hF hinj) := by
  ext z v w
  simp only [pullbackRestrict, SmoothRiemannianMetric.pullbackOfImmersion_inner,
    scaleMetric_inner]

theorem metricPullbackError_eq_metricDerivNorm (g : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ)
    (hc : 0 < c) (f : H.Carrier → N) (U : Opens H.Carrier)
    (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) (j : ℕ) (x : U) :
    Geometry.Hyperbolic.ckErr H g c f j x =
      metricDerivNorm j (pullbackRestrict H (scaleMetric c hc g) f U hF hinj)
        (H.metric.restrictOpen U) (H.metric.restrictOpen U) x := by
  have e1 : Geometry.Hyperbolic.ckErr H g c f j x = Geometry.Hyperbolic.ckErr H g c f j x := rfl
  rw [e1, ckErr_eq_scale H g c hc, ckErr_one_eq_raw]
  exact Geometry.Metric.Pullback.rawNorm_eq_metricDerivNorm (scaleMetric c hc g) H.metric f U hF hinj j x

theorem metricPullbackError_eq_rescaledMetricDerivNorm (g : ℝ → SmoothRiemannianMetric (𝓡 3) N) {t : ℝ} (ht : 0 < t)
    (f : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y)) {s : ℝ} (hs : t ≤ s)
    (j : ℕ) (x : U) :
    Geometry.Hyperbolic.ckErr H (g s) s⁻¹ f j x =
      metricDerivNorm j
        (rescaledMetric (fun r => pullbackRestrict H (g r) f U hF hinj) t ht s)
        (H.metric.restrictOpen U) (H.metric.restrictOpen U) x := by
  have hs0 : 0 < s := lt_of_lt_of_le ht hs
  rw [metricPullbackError_eq_metricDerivNorm H (g s) s⁻¹ (inv_pos.2 hs0) f U hF hinj j x,
    pullbackRestrict_scale H (g s) s⁻¹ (inv_pos.2 hs0) f U hF hinj]
  have key : ∀ (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') (m : SmoothRiemannianMetric (𝓡 3) U),
      c = c' → scaleMetric c hc m = scaleMetric c' hc' m := by
    intro c c' hc hc' m hcc
    subst hcc
    rfl
  unfold rescaledMetric
  rw [key (max s t)⁻¹ s⁻¹ _ (inv_pos.2 hs0) _ (by rw [max_eq_left hs])]

open DifferentialGeometry.RicciFlow in
theorem ckErr_window (g : ℝ → SmoothRiemannianMetric (𝓡 3) N)
    (f : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := U)) (hS : IsSolutionOn S D)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ 2 * t) (hreg : Icc t u ⊆ D.regular)
    (hgram : ∀ (x₀ : U) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × U => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (S.metric p.1) x₀ p.2 i j)
        (Icc t u ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet))
    (hmet : ∀ r ∈ Icc t u, S.metric r = pullbackRestrict H (g r) f U hF hinj)
    (N' : ℕ) (K : Set U) {η : ℝ} (hη : 0 ≤ η)
    (hdef : ∀ x ∈ K, ∀ r ∈ Ioo t u,
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (N' + 2)
        (defectJet S (H.metric.restrictOpen U) N' r x)) ≤ η * r) :
    ∀ s ∈ Icc t u, ∀ x ∈ K,
      Geometry.Hyperbolic.ckErr H (g s) s⁻¹ f N' x ≤ Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f N' x + η := by
  intro s hs x hx
  have hres : ∀ r ∈ Icc t u, rescaledMetric S.metric t ht r =
      rescaledMetric (fun r => pullbackRestrict H (g r) f U hF hinj) t ht r := by
    intro r hr
    unfold rescaledMetric
    rw [hmet r hr]
  have h1 := rescaled_metricDerivNorm_window S hS (H.metric.restrictOpen U) ht htu hu hreg
    hgram N' K hη hdef s hs x hx
  rw [hres s hs, hres t ⟨le_rfl, htu⟩] at h1
  rw [metricPullbackError_eq_rescaledMetricDerivNorm H g ht f U hF hinj hs.1 N' x,
    metricPullbackError_eq_rescaledMetricDerivNorm H g ht f U hF hinj le_rfl N' x]
  exact h1

open DifferentialGeometry.RicciFlow in
theorem ckErr_window_lt (g : ℝ → SmoothRiemannianMetric (𝓡 3) N)
    (f : H.Carrier → N) (U : Opens H.Carrier) (hF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y))
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := U)) (hS : IsSolutionOn S D)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ 2 * t) (hreg : Icc t u ⊆ D.regular)
    (hgram : ∀ (x₀ : U) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × U => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (S.metric p.1) x₀ p.2 i j)
        (Icc t u ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) x₀).baseSet))
    (hmet : ∀ r ∈ Icc t u, S.metric r = pullbackRestrict H (g r) f U hF hinj)
    (k : ℕ) (K : Set U) {δ η ε : ℝ} (hη : 0 ≤ η) (hδη : δ + η ≤ ε)
    (h0 : ∀ j ≤ k, ∀ x ∈ K, Geometry.Hyperbolic.ckErr H (g t) t⁻¹ f j x < δ)
    (hdef : ∀ j ≤ k, ∀ x ∈ K, ∀ r ∈ Ioo t u,
      Real.sqrt (normSq0S (H.metric.restrictOpen U) x (j + 2)
        (defectJet S (H.metric.restrictOpen U) j r x)) ≤ η * r) :
    ∀ j ≤ k, ∀ s ∈ Icc t u, ∀ x ∈ K, Geometry.Hyperbolic.ckErr H (g s) s⁻¹ f j x < ε := by
  intro j hj s hs x hx
  have := ckErr_window H g f U hF hinj S hS ht htu hu hreg hgram hmet j K hη
    (hdef j hj) s hs x hx
  linarith [h0 j hj x hx]

end Bridge

end DifferentialGeometry.RicciFlow.LongTime
