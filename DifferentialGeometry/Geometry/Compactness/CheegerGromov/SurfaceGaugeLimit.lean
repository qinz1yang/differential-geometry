module

public import DifferentialGeometry.Analysis.Elliptic.PoissonStability
public import DifferentialGeometry.Analysis.Integration.Measure.MetricConvergence
public import DifferentialGeometry.Analysis.Integration.Riemannian.Energy
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceGauge
public import DifferentialGeometry.Geometry.Metric.Convergence.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Operator.Hessian
public import DifferentialGeometry.Geometry.Operator.Laplacian

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis DifferentialGeometry.CheegerGromovCompactness
open _root_.Bundle MeasureTheory Filter Topology Set
open scoped _root_.Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

private local instance surfaceGaugeLimitMeasurable : MeasurableSpace M := borel M
private local instance surfaceGaugeLimitBorel : BorelSpace M := ⟨rfl⟩

theorem tracelessHess_eq_zero_of_limit (hdim : Module.finrank ℝ E = 2)
    (h : SmoothRiemannianMetric I M) (k : ℕ → SmoothRiemannianMetric I M)
    (kInf : SmoothRiemannianMetric I M) {lam B : ℝ} (hlam : 0 < lam)
    (hlow : ∀ j x (v : TangentSpace I x), lam * h.inner x v v ≤ (k j).inner x v v)
    (hbdd : ∀ j x, ∀ q ≤ 2, metricCovDerivNorm q (k j) h x ≤ B)
    (hconv : ∀ q ≤ 2, Tendsto (fun j => ⨆ x, metricDerivNorm q (k j) kInf h x) atTop (𝓝 0))
    (f : ℕ → C^∞⟮I, M; ℝ⟯) (fInf : C^∞⟮I, M; ℝ⟯)
    (hf : ∀ j, (∫ x, f j x ∂riemannianVolumeMeasure I M (k j)) = 0 ∧
      ∀ x, ΔG (k j) (f j) x = metricScalarAt (k j) x - 2)
    (hfInf : (∫ x, fInf x ∂riemannianVolumeMeasure I M kInf) = 0 ∧
      ∀ x, ΔG kInf fInf x = metricScalarAt kInf x - 2)
    (hM : Tendsto (fun j => ∫ x, normSq0S (k j) x 2 (tracelessHessAt (k j) (f j) x)
      ∂riemannianVolumeMeasure I M (k j)) atTop (𝓝 0)) :
    ∀ x, tracelessHessAt kInf fInf x = 0 := by
  classical
  rcases isEmpty_or_nonempty M with hM0 | hM0
  · intro x; exact isEmptyElim x
  obtain ⟨hlowInf, hbddInf, hclose, hR⟩ := DifferentialGeometry.Geometry.Metric.limit_metric_data (I := I) h k kInf hlam hlow hbdd hconv
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  have hRc : ∀ r : SmoothRiemannianMetric I M, Continuous fun x => metricScalarAt r x :=
    fun r => (metricScalar_smooth r).continuous
  let q : ℕ → C^∞⟮I, M; ℝ⟯ := fun j =>
    ⟨fun x => metricScalarAt (k j) x - 2, (metricScalar_smooth (k j)).sub contMDiff_const⟩
  let qInf : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => metricScalarAt kInf x - 2, (metricScalar_smooth kInf).sub contMDiff_const⟩
  have hpt0 := DifferentialGeometry.Geometry.Metric.eventually_derivNorm_lt_of_iSup (I := I) k kInf h 0 (hconv 0 (by norm_num))
  have hpt1 := DifferentialGeometry.Geometry.Metric.eventually_derivNorm_lt_of_iSup (I := I) k kInf h 1 (hconv 1 (by norm_num))
  have hg : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j → ∀ a : ℕ, a ≤ 1 → ∀ x : M,
      metricDerivNorm (I := I) a (k j) kInf h x < ε := by
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hpt0 ε hε
    obtain ⟨j₁, hj₁⟩ := hpt1 ε hε
    refine ⟨max j₀ j₁, fun j hj a ha x => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl
    · exact hj₀ j ((le_max_left _ _).trans hj) x
    · exact hj₁ j ((le_max_right _ _).trans hj) x
  have hq : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j → ∀ x : M, |q j x - qInf x| < ε := by
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hR (ε / 2) (by positivity)
    refine ⟨j₀, fun j hj x => ?_⟩
    have := hj₀ j hj x
    change |(metricScalarAt (k j) x - 2) - (metricScalarAt kInf x - 2)| < ε
    rw [sub_sub_sub_cancel_right]
    linarith
  obtain ⟨-, hE⟩ :=
    DifferentialGeometry.Analysis.Laplacian.tendsto_meanZero_poisson_of_metric_tendsto h kInf k
      hg q qInf hq f fInf (fun j => (hf j).1) (fun j x => (hf j).2 x) hfInf.1 hfInf.2
  have hfmc : ∀ r : SmoothRiemannianMetric I M,
      IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M r) :=
    fun r => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) r
  have hint : ∀ (r : SmoothRiemannianMetric I M) {G : M → ℝ}, Continuous G →
      Integrable G (riemannianVolumeMeasure I M r) :=
    fun r G hG => hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hQ : ∀ (r : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯),
      (∀ x, ΔG r u x = metricScalarAt r x - 2) →
      (∫ x, normSq0S r x 2 (tracelessHessAt r u x) ∂riemannianVolumeMeasure I M r) =
        (1 / 2 : ℝ) * (∫ x, (metricScalarAt r x - 2) ^ 2 ∂riemannianVolumeMeasure I M r) -
        (1 / 2 : ℝ) * ∫ x, metricScalarAt r x * normGradSqFun (I := I) r u x
          ∂riemannianVolumeMeasure I M r := by
    intro r u hu
    rw [integral_tracelessHess_normSq hdim r u]
    simp_rw [hu]
  obtain ⟨KR, hKR⟩ := isCompact_univ.exists_bound_of_continuousOn (hRc kInf).continuousOn
  have hKR0 : 0 ≤ KR := (norm_nonneg _).trans (hKR (Classical.arbitrary M) (Set.mem_univ _))
  have hA : Tendsto (fun j => ∫ x, (metricScalarAt (k j) x - 2) ^ 2
      ∂riemannianVolumeMeasure I M (k j)) atTop
      (𝓝 (∫ x, (metricScalarAt kInf x - 2) ^ 2 ∂riemannianVolumeMeasure I M kInf)) := by
    refine DifferentialGeometry.Analysis.Integration.Measure.tendsto_integral_of_quadratic_close (I := I) k kInf hclose _ _
      (fun j => ((hRc (k j)).sub continuous_const).pow 2) (((hRc kInf).sub continuous_const).pow 2)
      fun ε hε => ?_
    obtain ⟨j₀, hj₀⟩ := hR (min 1 (ε / (2 * KR + 5))) (lt_min one_pos (by positivity))
    refine ⟨j₀, fun j hj x => ?_⟩
    have h1 := hj₀ j hj x
    have hR' : |metricScalarAt kInf x| ≤ KR := (Real.norm_eq_abs _) ▸ hKR x (Set.mem_univ x)
    have hm1 : min 1 (ε / (2 * KR + 5)) ≤ 1 := min_le_left _ _
    have hm2 : min 1 (ε / (2 * KR + 5)) ≤ ε / (2 * KR + 5) := min_le_right _ _
    have heq : (metricScalarAt (k j) x - 2) ^ 2 - (metricScalarAt kInf x - 2) ^ 2 =
        (metricScalarAt (k j) x - metricScalarAt kInf x) *
          ((metricScalarAt (k j) x - metricScalarAt kInf x) + 2 * metricScalarAt kInf x - 4) := by
      ring
    rw [heq, abs_mul]
    have h2 : |(metricScalarAt (k j) x - metricScalarAt kInf x) + 2 * metricScalarAt kInf x - 4|
        ≤ 2 * KR + 5 := by
      calc _ ≤ |metricScalarAt (k j) x - metricScalarAt kInf x| + |2 * metricScalarAt kInf x| +
            |(4 : ℝ)| := abs_sub_le_iff.2 ⟨by
              have := abs_add_le (metricScalarAt (k j) x - metricScalarAt kInf x)
                (2 * metricScalarAt kInf x)
              linarith [le_abs_self (4 : ℝ), abs_nonneg (4 : ℝ),
                le_abs_self ((metricScalarAt (k j) x - metricScalarAt kInf x) +
                  2 * metricScalarAt kInf x)], by
              have := abs_add_le (metricScalarAt (k j) x - metricScalarAt kInf x)
                (2 * metricScalarAt kInf x)
              linarith [neg_abs_le ((metricScalarAt (k j) x - metricScalarAt kInf x) +
                  2 * metricScalarAt kInf x), abs_nonneg (4 : ℝ), le_abs_self (4 : ℝ)]⟩
        _ ≤ 1 + 2 * KR + 4 := by
            rw [abs_mul, abs_two]; norm_num; linarith
        _ = 2 * KR + 5 := by ring
    calc |metricScalarAt (k j) x - metricScalarAt kInf x| *
          |(metricScalarAt (k j) x - metricScalarAt kInf x) + 2 * metricScalarAt kInf x - 4|
        ≤ ε / (2 * KR + 5) * (2 * KR + 5) :=
          mul_le_mul (h1.trans hm2) h2 (abs_nonneg _) (by positivity)
      _ = ε := by field_simp
  have hfix := tendsto_integral_scalar_mul_normGradSq (I := I) k kInf hclose hR fInf 0
  simp only [add_zero] at hfix
  have hGI := tendsto_integral_normGradSq (I := I) k kInf hclose fInf
  set GI := ∫ x, normGradSqFun (I := I) kInf fInf x ∂riemannianVolumeMeasure I M kInf with hGIdef
  have hRb : ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, |metricScalarAt (k j) x| ≤ KR + 1 := by
    obtain ⟨j₀, hj₀⟩ := hR 1 one_pos
    refine ⟨j₀, fun j hj x => ?_⟩
    have h1 := hj₀ j hj x
    have h2 : |metricScalarAt kInf x| ≤ KR := (Real.norm_eq_abs _) ▸ hKR x (Set.mem_univ x)
    calc |metricScalarAt (k j) x| = |(metricScalarAt (k j) x - metricScalarAt kInf x) +
          metricScalarAt kInf x| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 + KR := add_le_add h1 h2
      _ = KR + 1 := by ring
  have hPb : ∃ j₀ : ℕ, ∀ j, j₀ ≤ j →
      (∫ x, normGradSqFun (I := I) (k j) fInf x ∂riemannianVolumeMeasure I M (k j)) ≤
        |GI| + 1 := by
    obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.1 hGI 1 one_pos
    refine ⟨j₀, fun j hj => ?_⟩
    have := hj₀ j hj
    rw [Real.dist_eq] at this
    linarith [le_abs_self GI, (abs_lt.1 this).2]
  have hsub := tendsto_integral_scalar_mul_normGradSq_sub (I := I) k f fInf (by linarith)
    (by positivity) hRb hPb hE
  have hB := hfix.add hsub
  simp only [add_sub_cancel, add_zero] at hB
  have hQj : (fun j => ∫ x, normSq0S (k j) x 2 (tracelessHessAt (k j) (f j) x)
      ∂riemannianVolumeMeasure I M (k j)) = fun j =>
      (1 / 2 : ℝ) * (∫ x, (metricScalarAt (k j) x - 2) ^ 2 ∂riemannianVolumeMeasure I M (k j)) -
        (1 / 2 : ℝ) * ∫ x, metricScalarAt (k j) x * normGradSqFun (I := I) (k j) (f j) x
          ∂riemannianVolumeMeasure I M (k j) := by
    funext j
    exact hQ (k j) (f j) (hf j).2
  have hlim := (hA.const_mul (1 / 2 : ℝ)).sub (hB.const_mul (1 / 2 : ℝ))
  rw [← hQj] at hlim
  have hzero := tendsto_nhds_unique hlim hM
  rw [← hQ kInf fInf hfInf.2] at hzero
  have hcont : Continuous (fun x : M => normSq0S (I := I) kInf x 2
      (tracelessHessAt (I := I) kInf fInf x)) := by
    have hΔ : Continuous (fun x : M => ΔG (I := I) kInf fInf x) :=
      (Δ_g_contMDiff kInf fInf).continuous
    exact ((continuous_normSq_hessTensor hdim kInf fInf).sub ((hΔ.pow 2).div_const 2)).congr
      fun x => (surfaceEntropy_traceFree_hessian_norm kInf hdim fInf x).symm
  have hnn : ∀ x, 0 ≤ normSq0S kInf x 2 (tracelessHessAt kInf fInf x) :=
    fun x => normSq0S_nonneg (I := I) kInf x 2 _
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => hnn x) (hint kInf hcont)).1 hzero
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) kInf
  have heq := (Continuous.ae_eq_iff_eq (riemannianVolumeMeasure I M kInf) hcont
    continuous_const).1 hae
  intro x
  exact (normSq0S_eq_zero_iff (I := I) kInf x 2 _).1 (congrFun heq x)

end DifferentialGeometry.Geometry
