module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.DerivativeScaleENorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.UniformMetricTimeBounds

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def rescaledMetric (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (ht : 0 < t) (s : ℝ) :
    SmoothRiemannianMetric I M :=
  scaleMetric (max s t)⁻¹ (inv_pos.2 (lt_max_of_lt_right ht)) (g s)

def defectJet (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (h : SmoothRiemannianMetric I M) (N : ℕ) (r : ℝ) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (N + 2) x :=
  metricCovDeriv (S.metric r) h N x +
    (2 * r) • DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (fun _ s => S.metric s) h N 0 r x

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem rescaled_hgram (g : ℝ → SmoothRiemannianMetric I M) {t u : ℝ} (ht : 0 < t)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (g p.1) x₀ p.2 i j)
        (Icc t u ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x₀ : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
        (rescaledMetric g t ht p.1) x₀ p.2 i j)
      (Icc t u ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  have hinv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => (p.1)⁻¹)
      (Icc t u ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => s⁻¹) (Ioi 0) :=
      (contDiffOn_inv ℝ).mono (fun s hs => ne_of_gt hs)
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => s⁻¹) (Ioi 0) :=
      h1.contMDiffOn
    exact h2.comp contMDiff_fst.contMDiffOn
      (fun p hp => lt_of_lt_of_le ht hp.1.1)
  refine (hinv.mul (hgram x₀ i j)).congr ?_
  intro p hp
  have hmax : max p.1 t = p.1 := max_eq_left hp.1.1
  simp only [rescaledMetric, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
    scaleMetric_inner, hmax]
  rfl

theorem rescaled_metricDerivNorm_duhamel {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (h : SmoothRiemannianMetric I M) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u)
    (hreg : Icc t u ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (S.metric p.1) x₀ p.2 i j)
        (Icc t u ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (N : ℕ) (K : Set M) {η : ℝ} (hη : 0 ≤ η)
    (hdef : ∀ x ∈ K, ∀ r ∈ Ioo t u,
      Real.sqrt (normSq0S h x (N + 2) (defectJet S h N r x)) ≤ η * r) :
    ∀ s ∈ Icc t u, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (rescaledMetric S.metric t ht s)
        (rescaledMetric S.metric t ht t) h x ≤ (η / t) * |s - t| := by
  let Ev : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (N + 2) x :=
    fun r x => (-(r⁻¹ ^ 2)) • defectJet S h N r x
  have hev : ∀ x ∈ K, ∀ s ∈ Ioo t u, ∀ v : Fin (N + 2) → TangentSpace I x,
      HasDerivAt (fun r => metricCovDeriv (rescaledMetric S.metric t ht r) h N x v)
        (Ev s x v) s := by
    intro x _ s hs v
    have hs0 : 0 < s := lt_trans ht hs.1
    have hF := reference_metric_interior_evolution S hS h N (hreg (Ioo_subset_Icc_self hs)) x v
    have hmaxev : (fun r : ℝ => (max r t)⁻¹) =ᶠ[𝓝 s] fun r => r⁻¹ := by
      filter_upwards [Ioi_mem_nhds hs.1] with r hr
      rw [max_eq_left (le_of_lt hr)]
    have hI : HasDerivAt (fun r : ℝ => (max r t)⁻¹) (-(s ^ 2)⁻¹) s := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hmaxev
      simpa using (hasDerivAt_inv (ne_of_gt hs0))
    have hfun : (fun r => metricCovDeriv (rescaledMetric S.metric t ht r) h N x v) =
        fun r => (max r t)⁻¹ * metricCovDeriv (S.metric r) h N x v := by
      funext r
      simp only [rescaledMetric, DifferentialGeometry.Geometry.Metric.metricCovDeriv_scaleMetric_left]
      rfl
    rw [hfun]
    have hP := hI.mul hF
    convert hP using 1
    simp only [Ev, defectJet, smul_apply, add_apply,
      smul_eq_mul, max_eq_left (le_of_lt hs.1)]
    field_simp
    ring
  have hb : ∀ x ∈ K, ∀ s ∈ Ioo t u,
      Real.sqrt (normSq0S h x (N + 2) (Ev s x)) ≤ η / t := by
    intro x hx s hs
    have hs0 : 0 < s := lt_trans ht hs.1
    have hd := hdef x hx s hs
    simp only [Ev]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul, abs_neg, abs_of_nonneg (by positivity)]
    calc (s⁻¹ ^ 2) * Real.sqrt (normSq0S h x (N + 2) (defectJet S h N s x))
        ≤ (s⁻¹ ^ 2) * (η * s) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = η / s := by field_simp
      _ ≤ η / t := div_le_div_of_nonneg_left hη ht hs.1.le
  intro s hs x hx
  exact Geometry.Metric.metricDerivNorm_le_of_closed_evolution (rescaledMetric S.metric t ht) t u
    (rescaled_hgram S.metric ht hgram) h N Ev K (η / t) (div_nonneg hη ht.le)
    hev hb s hs t ⟨le_rfl, htu⟩ x hx

theorem rescaled_metricDerivNorm_window {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (h : SmoothRiemannianMetric I M) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : u ≤ 2 * t)
    (hreg : Icc t u ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (S.metric p.1) x₀ p.2 i j)
        (Icc t u ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (N : ℕ) (K : Set M) {η : ℝ} (hη : 0 ≤ η)
    (hdef : ∀ x ∈ K, ∀ r ∈ Ioo t u,
      Real.sqrt (normSq0S h x (N + 2) (defectJet S h N r x)) ≤ η * r) :
    ∀ s ∈ Icc t u, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (rescaledMetric S.metric t ht s) h h x ≤
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm N (rescaledMetric S.metric t ht t) h h x + η := by
  intro s hs x hx
  have h1 := rescaled_metricDerivNorm_duhamel S hS h ht htu hreg hgram N K hη hdef s hs x hx
  have h2 := metricDerivNorm_triangle N (rescaledMetric S.metric t ht s)
    (rescaledMetric S.metric t ht t) h h x
  have h3 : (η / t) * |s - t| ≤ η := by
    have : |s - t| ≤ t := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    calc (η / t) * |s - t| ≤ (η / t) * t :=
          mul_le_mul_of_nonneg_left this (div_nonneg hη ht.le)
      _ = η := by field_simp
  linarith

end DifferentialGeometry.RicciFlow.LongTime
