module

public import DifferentialGeometry.Analysis.Integration.Measure.MetricConvergence
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
public import DifferentialGeometry.Analysis.InnerProductSpace.Elementary
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.IntegrationByParts
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Operator.Gradient
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Metric.PointwiseInner
open Bundle MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {s : ℕ}

local instance energyMeasurable : MeasurableSpace M := borel M
private local instance energyBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem tensorL2Inner_eq_integral (g : SmoothRiemannianMetric I M)
    (T T' : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    tensorL2Inner (I := I) (M := M) g 0 s
        (ccLift0S (I := I) g T).toFun (ccLift0S (I := I) g T').toFun =
      ∫ x, inner0S (I := I) g x s (T x) (T' x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [tensorL2Inner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change tensorInnerPointwise (I := I) (M := M) g 0 s x
      ((ccLift0S (I := I) g T).toFun x) ((ccLift0S (I := I) g T').toFun x) =
    inner0S (I := I) g x s (T x) (T' x)
  rw [show (ccLift0S (I := I) g T).toFun x =
      TensorField.TensorRSSpace.toModel ((ccLift0S (I := I) g T).toSection x) from rfl,
    show (ccLift0S (I := I) g T').toFun x =
      TensorField.TensorRSSpace.toModel ((ccLift0S (I := I) g T').toSection x) from rfl,
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorInnerPointwise_eq_inner0S (I := I) g s x, ccLift0S_unit, ccLift0S_unit]


omit [ConnectedSpace M] in
theorem integral_inner_roughLap_eq_neg (g : SmoothRiemannianMetric I M)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    (∫ x, inner0S (I := I) g x s (roughLap0SField (I := I) g T x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -∫ x, normSq0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := l2Inner_nabla_self_eq_neg_lap (I := I) g T
  rw [tensorL2Inner_eq_integral (I := I) g (metricNabla0S (I := I) g T)
      (metricNabla0S (I := I) g T),
    tensorL2Inner_eq_integral (I := I) g T (roughLap0SField (I := I) g T)] at h
  rw [show (∫ x, inner0S (I := I) g x s (roughLap0SField (I := I) g T x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, inner0S (I := I) g x s (T x) (roughLap0SField (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      inner0S_comm (I := I) g x s _ _)]
  rw [show (∫ x, normSq0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x)
        (metricNabla0S (I := I) g T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from rfl]
  linarith [h]


omit [ConnectedSpace M] in
theorem integral_inner_covDiv_eq_neg (g : SmoothRiemannianMetric I M)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (V : TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    (∫ x, inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -∫ x, inner0S (I := I) g x (s + 1) (metricNabla0S (I := I) g T x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have h := l2Inner_nabla_eq_neg_div (I := I) g T V
  rw [tensorL2Inner_eq_integral (I := I) g (metricNabla0S (I := I) g T) V,
    tensorL2Inner_eq_integral (I := I) g T (covDiv0SField (I := I) g V)] at h
  rw [show (∫ x, inner0S (I := I) g x s (covDiv0SField (I := I) g V x) (T x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, inner0S (I := I) g x s (T x) (covDiv0SField (I := I) g V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from
    integral_congr_ae (Filter.Eventually.of_forall fun x =>
      inner0S_comm (I := I) g x s _ _)]
  linarith [h]


omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem tendsto_integral_scalar_mul_normGradSq_sub (k : ℕ → SmoothRiemannianMetric I M)
    (f : ℕ → C^∞⟮I, M; ℝ⟯) (fInf : C^∞⟮I, M; ℝ⟯) {K P : ℝ} (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hRb : ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, |metricScalarAt (k j) x| ≤ K)
    (hPb : ∃ j₀ : ℕ, ∀ j, j₀ ≤ j →
      (∫ x, normGradSqFun (I := I) (k j) fInf x ∂riemannianVolumeMeasure I M (k j)) ≤ P)
    (hE : Tendsto (fun j => ∫ x, (k j).inner x
        ((gradG (I := I) (k j) (f j - fInf) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ((gradG (I := I) (k j) (f j - fInf) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
        ∂riemannianVolumeMeasure I M (k j)) atTop (𝓝 0)) :
    Tendsto (fun j => (∫ x, metricScalarAt (k j) x * normGradSqFun (I := I) (k j) (f j) x
      ∂riemannianVolumeMeasure I M (k j)) - ∫ x, metricScalarAt (k j) x *
        normGradSqFun (I := I) (k j) fInf x ∂riemannianVolumeMeasure I M (k j)) atTop (𝓝 0) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  have hfmc : ∀ r : SmoothRiemannianMetric I M,
      IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M r) :=
    fun r => riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) r
  have hint : ∀ (r : SmoothRiemannianMetric I M) {G : M → ℝ}, Continuous G →
      Integrable G (riemannianVolumeMeasure I M r) :=
    fun r G hG => hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRc : ∀ r : SmoothRiemannianMetric I M, Continuous fun x => metricScalarAt r x :=
    fun r => (metricScalar_smooth r).continuous
  have hGc : ∀ (r : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯),
      Continuous fun x => normGradSqFun (I := I) r u x :=
    fun r u => normGradSqFun_continuous r u.contMDiff
  have hGnn : ∀ (r : SmoothRiemannianMetric I M) (u : M → ℝ) x, 0 ≤ normGradSqFun (I := I) r u x :=
    fun r u x => by
      simp only [normGradSqFun_def]
      by_cases hv : gradFun (I := I) r u x = 0
      · rw [hv]; simp
      · exact (r.pos x _ hv).le
  obtain ⟨j₁, hj₁⟩ := hRb
  obtain ⟨j₂, hj₂⟩ := hPb
  refine Metric.tendsto_atTop.2 fun η hη => ?_
  set c : ℝ := η / (4 * (K + 1) * (P + 1)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨j₃, hj₃⟩ := Metric.tendsto_atTop.1 hE (η / (2 * (K + 1) * (1 + 1 / c)))
    (by positivity)
  refine ⟨max j₁ (max j₂ j₃), fun j hj => ?_⟩
  have hj1 : j₁ ≤ j := (le_max_left _ _).trans hj
  have hj2 : j₂ ≤ j := (le_max_left _ _).trans ((le_max_right _ _).trans hj)
  have hj3 : j₃ ≤ j := (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  set μj := riemannianVolumeMeasure I M (k j) with hμj
  set Fj := fun x => (k j).inner x
      ((gradG (I := I) (k j) (f j - fInf) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
      ((gradG (I := I) (k j) (f j - fInf) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
    with hFj
  set Gj := fun x => normGradSqFun (I := I) (k j) fInf x with hGj
  have hFnn : ∀ x, 0 ≤ Fj x := fun x => by
    simp only [hFj]
    by_cases hv : (gradG (I := I) (k j) (f j - fInf) :
        Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = 0
    · rw [hv]; simp
    · exact ((k j).pos x _ hv).le
  have hEj0 : 0 ≤ ∫ x, Fj x ∂μj := integral_nonneg hFnn
  have hEjlt : (∫ x, Fj x ∂μj) < η / (2 * (K + 1) * (1 + 1 / c)) := by
    have := hj₃ j hj3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hEj0] at this
    exact this
  have hPj : (∫ x, Gj x ∂μj) ≤ P := hj₂ j hj2
  have hgrad : ∀ x, gradFun (I := I) (k j) (⇑(f j)) x =
      gradFun (I := I) (k j) (⇑(f j - fInf)) x + gradFun (I := I) (k j) (⇑fInf) x := by
    intro x
    have hfun : (⇑(f j) : M → ℝ) = ⇑(f j - fInf) + ⇑fInf := by
      funext y; simp
    rw [hfun]
    exact DifferentialGeometry.Geometry.Operator.gradFun_add (I := I) (k j)
      ((f j - fInf).contMDiff.mdifferentiableAt (by simp))
      (fInf.contMDiff.mdifferentiableAt (by simp))
  have hpt : ∀ x, |metricScalarAt (k j) x * normGradSqFun (I := I) (k j) (f j) x -
      metricScalarAt (k j) x * normGradSqFun (I := I) (k j) fInf x| ≤
      (K + 1) * ((1 + 1 / c) * Fj x + c * Gj x) := by
    intro x
    rw [← mul_sub, abs_mul]
    refine mul_le_mul ((hj₁ j hj1 x).trans (by linarith)) ?_ (abs_nonneg _) (by positivity)
    simp only [hFj, hGj, normGradSqFun_def, grad_g_apply]
    rw [hgrad x]
    exact abs_inner_add_sub_le (I := I) (k j) x _ _ hc0
  have hc1 : Continuous Fj := (contMDiff_g_inner_of_smooth_sections (I := I) (k j) _ _).continuous
  have hI1 : Integrable (fun x => metricScalarAt (k j) x *
      normGradSqFun (I := I) (k j) (f j) x) μj := hint (k j) ((hRc (k j)).mul (hGc (k j) (f j)))
  have hI2 : Integrable (fun x => metricScalarAt (k j) x *
      normGradSqFun (I := I) (k j) fInf x) μj := hint (k j) ((hRc (k j)).mul (hGc (k j) fInf))
  have hIF : Integrable (fun x => (1 + 1 / c) * Fj x) μj := hint (k j) (continuous_const.mul hc1)
  have hIG : Integrable (fun x => c * Gj x) μj :=
    hint (k j) (continuous_const.mul (hGc (k j) fInf))
  have hmono : (∫ x, |metricScalarAt (k j) x * normGradSqFun (I := I) (k j) (f j) x -
      metricScalarAt (k j) x * normGradSqFun (I := I) (k j) fInf x| ∂μj) ≤
      ∫ x, (K + 1) * ((1 + 1 / c) * Fj x + c * Gj x) ∂μj :=
    integral_mono (hI1.sub hI2).abs ((hIF.add hIG).const_mul _) hpt
  have hval : (∫ x, (K + 1) * ((1 + 1 / c) * Fj x + c * Gj x) ∂μj) =
      (K + 1) * ((1 + 1 / c) * (∫ x, Fj x ∂μj) + c * ∫ x, Gj x ∂μj) := by
    rw [integral_const_mul, integral_add hIF hIG, integral_const_mul, integral_const_mul]
  rw [Real.dist_eq, sub_zero, ← integral_sub hI1 hI2]
  refine (abs_integral_le_integral_abs).trans_lt (hmono.trans_lt ?_)
  rw [hval]
  have hG0 : 0 ≤ ∫ x, Gj x ∂μj := integral_nonneg fun x => hGnn _ _ x
  have h1 : (K + 1) * ((1 + 1 / c) * ∫ x, Fj x ∂μj) < η / 2 := by
    have hpos : 0 < (K + 1) * (1 + 1 / c) := by positivity
    calc (K + 1) * ((1 + 1 / c) * ∫ x, Fj x ∂μj) = ((K + 1) * (1 + 1 / c)) * ∫ x, Fj x ∂μj := by
          ring
      _ < ((K + 1) * (1 + 1 / c)) * (η / (2 * (K + 1) * (1 + 1 / c))) :=
          mul_lt_mul_of_pos_left hEjlt hpos
      _ = η / 2 := by field_simp
  have h2 : (K + 1) * (c * ∫ x, Gj x ∂μj) ≤ η / 4 := by
    calc (K + 1) * (c * ∫ x, Gj x ∂μj) ≤ (K + 1) * (c * (P + 1)) := by
          gcongr; linarith only [hPj, hc0.le, hc0, hK, hP]
      _ = η / 4 := by rw [hc]; field_simp
  nlinarith only [h1, h2, hη, hG0, hc0, hK, hP]


omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem tendsto_integral_scalar_mul_normGradSq (k : ℕ → SmoothRiemannianMetric I M)
    (kInf : SmoothRiemannianMetric I M)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x (v : TangentSpace I x),
      |(k j).inner x v v - kInf.inner x v v| ≤ δ * kInf.inner x v v)
    (hR : ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x,
      |metricScalarAt (k j) x - metricScalarAt kInf x| ≤ ε)
    (fInf : C^∞⟮I, M; ℝ⟯) (w : ℝ) :
    Tendsto (fun j => ∫ x, (metricScalarAt (k j) x + w) * normGradSqFun (I := I) (k j) fInf x
        ∂riemannianVolumeMeasure I M (k j)) atTop
      (𝓝 (∫ x, (metricScalarAt kInf x + w) * normGradSqFun (I := I) kInf fInf x
        ∂riemannianVolumeMeasure I M kInf)) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : ∀ r : SmoothRiemannianMetric I M, riemannianVolumeMeasure I M r = 0 :=
      fun r => Measure.eq_zero_of_isEmpty _
    simp only [h0, integral_zero_measure]
    exact tendsto_const_nhds
  have hRc : ∀ r : SmoothRiemannianMetric I M, Continuous fun x => metricScalarAt r x :=
    fun r => (metricScalar_smooth r).continuous
  have hGc : ∀ (r : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯),
      Continuous fun x => normGradSqFun (I := I) r u x :=
    fun r u => normGradSqFun_continuous r u.contMDiff
  have hGnn : ∀ (r : SmoothRiemannianMetric I M) (u : M → ℝ) x, 0 ≤ normGradSqFun (I := I) r u x :=
    fun r u x => by
      simp only [normGradSqFun_def]
      by_cases hv : gradFun (I := I) r u x = 0
      · rw [hv]; simp
      · exact (r.pos x _ hv).le
  obtain ⟨KG, hKG⟩ := isCompact_univ.exists_bound_of_continuousOn (hGc kInf fInf).continuousOn
  obtain ⟨KR, hKR⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hRc kInf).add (continuous_const : Continuous fun _ : M => w)).continuousOn
  have hKG0 : 0 ≤ KG := (norm_nonneg _).trans (hKG (Classical.arbitrary M) (Set.mem_univ _))
  have hKR0 : 0 ≤ KR := (norm_nonneg _).trans (hKR (Classical.arbitrary M) (Set.mem_univ _))
  refine DifferentialGeometry.Analysis.Integration.Measure.tendsto_integral_of_quadratic_close (I := I) k kInf hclose _ _
    (fun j => ((hRc (k j)).add continuous_const).mul (hGc (k j) fInf))
    (((hRc kInf).add continuous_const).mul (hGc kInf fInf)) fun ε hε => ?_
  obtain ⟨j₁, hj₁⟩ := hR (ε / (4 * KG + 1)) (by positivity)
  obtain ⟨j₂, hj₂⟩ := hclose (min (1 / 2) (ε / (4 * (KR + 1) * (KG + 1))))
    (lt_min (by norm_num) (by positivity))
  refine ⟨max j₁ j₂, fun j hj x => ?_⟩
  have h1 := hj₁ j ((le_max_left _ _).trans hj) x
  set δ := min (1 / 2 : ℝ) (ε / (4 * (KR + 1) * (KG + 1))) with hδ
  have hδ0 : 0 ≤ δ := (lt_min (by norm_num) (by positivity)).le
  have hδ12 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (4 * (KR + 1) * (KG + 1)) := min_le_right _ _
  have h2 := normGradSq_close_of_metric_close (I := I) (k j) kInf hδ0 hδ12
    (hj₂ j ((le_max_right _ _).trans hj)) fInf x
  have hG : normGradSqFun (I := I) kInf fInf x ≤ KG :=
    (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hKG x (Set.mem_univ x))
  have hR' : |metricScalarAt kInf x + w| ≤ KR := (Real.norm_eq_abs _) ▸ hKR x (Set.mem_univ x)
  have hG0 := hGnn kInf fInf x
  have hGj0 := hGnn (k j) fInf x
  have hGj : normGradSqFun (I := I) (k j) fInf x ≤ 2 * KG := by
    have h2' := (abs_le.1 h2).2
    nlinarith only [h2', hG, hG0, hδ12]
  have hd2 : |normGradSqFun (I := I) (k j) fInf x - normGradSqFun (I := I) kInf fInf x| ≤
      ε / (2 * (KR + 1)) := by
    refine h2.trans ?_
    calc 2 * δ * normGradSqFun (I := I) kInf fInf x ≤
        2 * (ε / (4 * (KR + 1) * (KG + 1))) * (KG + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hδε (by norm_num)) ?_ hG0
            (by positivity)
          linarith only [hG]
      _ = ε / (2 * (KR + 1)) := by field_simp; ring
  have heq : (metricScalarAt (k j) x + w) * normGradSqFun (I := I) (k j) fInf x -
      (metricScalarAt kInf x + w) * normGradSqFun (I := I) kInf fInf x =
      (metricScalarAt (k j) x - metricScalarAt kInf x) * normGradSqFun (I := I) (k j) fInf x +
      (metricScalarAt kInf x + w) * (normGradSqFun (I := I) (k j) fInf x -
        normGradSqFun (I := I) kInf fInf x) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hGj0]
  have e1 : |metricScalarAt (k j) x - metricScalarAt kInf x| *
      normGradSqFun (I := I) (k j) fInf x ≤ ε / (4 * KG + 1) * (2 * KG) :=
    mul_le_mul h1 hGj hGj0 (by positivity)
  have e2 : |metricScalarAt kInf x + w| * |normGradSqFun (I := I) (k j) fInf x -
      normGradSqFun (I := I) kInf fInf x| ≤ KR * (ε / (2 * (KR + 1))) :=
    mul_le_mul hR' hd2 (abs_nonneg _) hKR0
  have e3 : ε / (4 * KG + 1) * (2 * KG) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε.le]
  have e4 : KR * (ε / (2 * (KR + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε.le]
  linarith only [e1, e2, e3, e4]


omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem tendsto_integral_normGradSq (k : ℕ → SmoothRiemannianMetric I M)
    (kInf : SmoothRiemannianMetric I M)
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x (v : TangentSpace I x),
      |(k j).inner x v v - kInf.inner x v v| ≤ δ * kInf.inner x v v)
    (fInf : C^∞⟮I, M; ℝ⟯) :
    Tendsto (fun j => ∫ x, normGradSqFun (I := I) (k j) fInf x
        ∂riemannianVolumeMeasure I M (k j)) atTop
      (𝓝 (∫ x, normGradSqFun (I := I) kInf fInf x ∂riemannianVolumeMeasure I M kInf)) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : ∀ r : SmoothRiemannianMetric I M, riemannianVolumeMeasure I M r = 0 :=
      fun r => Measure.eq_zero_of_isEmpty _
    simp only [h0, integral_zero_measure]
    exact tendsto_const_nhds
  have hGc : ∀ (r : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯),
      Continuous fun x => normGradSqFun (I := I) r u x :=
    fun r u => normGradSqFun_continuous r u.contMDiff
  obtain ⟨KG, hKG⟩ := isCompact_univ.exists_bound_of_continuousOn (hGc kInf fInf).continuousOn
  have hKG0 : 0 ≤ KG := (norm_nonneg _).trans (hKG (Classical.arbitrary M) (Set.mem_univ _))
  refine DifferentialGeometry.Analysis.Integration.Measure.tendsto_integral_of_quadratic_close (I := I) k kInf hclose _ _ (fun j => hGc (k j) fInf)
    (hGc kInf fInf) fun ε hε => ?_
  obtain ⟨j₀, hj₀⟩ := hclose (min (1 / 2) (ε / (2 * KG + 1))) (lt_min (by norm_num)
    (by positivity))
  refine ⟨j₀, fun j hj x => ?_⟩
  have hδ0 : 0 ≤ min (1 / 2 : ℝ) (ε / (2 * KG + 1)) := (lt_min (by norm_num) (by positivity)).le
  have h1 := normGradSq_close_of_metric_close (I := I) (k j) kInf hδ0 (min_le_left _ _) (hj₀ j hj) fInf x
  have hG : normGradSqFun (I := I) kInf fInf x ≤ KG :=
    (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ hKG x (Set.mem_univ x))
  have hG0 : 0 ≤ normGradSqFun (I := I) kInf fInf x := by
    simp only [normGradSqFun_def]
    by_cases hv : gradFun (I := I) kInf fInf x = 0
    · rw [hv]; simp
    · exact (kInf.pos x _ hv).le
  refine h1.trans ?_
  have : min (1 / 2 : ℝ) (ε / (2 * KG + 1)) ≤ ε / (2 * KG + 1) := min_le_right _ _
  calc 2 * min (1 / 2) (ε / (2 * KG + 1)) * normGradSqFun (I := I) kInf fInf x
      ≤ 2 * (ε / (2 * KG + 1)) * KG := by gcongr
    _ ≤ ε := by
        rw [mul_comm 2, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith only [hε, hKG0]


end DifferentialGeometry.Analysis
