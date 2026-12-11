module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.MetricLocality
public import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def metricFamilyRmControlledOnParabolicBall
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M) (r : ℝ) : Prop :=
  ∀ s ∈ Icc (t - r ^ 2) t, ∀ y : M,
    riemannianEDistOf (I := I) (g s) x y < ENNReal.ofReal r →
      r ^ 4 * Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g s) y ≤ 1

def kappaNoncollapsedBelowScaleFrom
    (g : ℝ → SmoothRiemannianMetric I M) (kappa rho : ℝ) (T : Set ℝ := univ) : Prop :=
  0 < rho ∧ 0 < kappa ∧ ∀ (t : ℝ) (x : M) (r : ℝ), 0 < r → r ≤ rho →
    Icc (t - r ^ 2) t ⊆ T →
      metricFamilyRmControlledOnParabolicBall g t x r →
        ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
          riemannianVolumeMeasure I M (g t) (riemannianBallOf (I := I) (g t) x r)

def metricFormLeOnParabolicBalls
    (g' g : ℝ → SmoothRiemannianMetric I M) (rho : ℝ) (T : Set ℝ := univ) : Prop :=
  ∀ t ∈ T, ∀ (r : ℝ), 0 < r → r ≤ rho →
    ∀ s ∈ Icc (t - r ^ 2) t, ∀ y : M, ∀ v : TangentSpace I y,
      (g' s).inner y v v ≤ (g s).inner y v v

def metricEqOnNeighborhoodsOfParabolicBalls
    (g g' : ℝ → SmoothRiemannianMetric I M) (rho : ℝ) (T : Set ℝ := univ) : Prop :=
  ∀ t ∈ T, ∀ (x : M) (r : ℝ), 0 < r → r ≤ rho →
    ∀ s ∈ Icc (t - r ^ 2) t,
      ∃ U : Set M, IsOpen U ∧ riemannianBallOf (I := I) (g' s) x r ⊆ U ∧
        ∀ y ∈ U, ∀ v w : TangentSpace I y,
          (g' s).inner y v w = (g s).inner y v w

def spatialMetricFamilyRmControlledOnBall
    (g : ℝ → SmoothRiemannianMetric I M) (t : ℝ) (x : M) (r : ℝ) : Prop :=
  ∀ y : M, riemannianEDistOf (I := I) (g t) x y < ENNReal.ofReal r →
    r ^ 4 * Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g t) y ≤ 1

def spatiallyKappaNoncollapsedBelowScaleFrom
    (g : ℝ → SmoothRiemannianMetric I M) (kappa rho : ℝ) (T : Set ℝ := univ) : Prop :=
  0 < rho ∧ 0 < kappa ∧ ∀ (t : ℝ) (x : M) (r : ℝ), 0 < r → r ≤ rho → t ∈ T →
    spatialMetricFamilyRmControlledOnBall g t x r →
      ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
        riemannianVolumeMeasure I M (g t) (riemannianBallOf (I := I) (g t) x r)

theorem volume_lower_of_metricComparison
    (g g' : ℝ → SmoothRiemannianMetric I M) {t : ℝ} {x : M} {r kappa : ℝ}
    (hle : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y : M, ∀ v : TangentSpace I y,
      (g' s).inner y v v ≤ (g s).inner y v v)
    (hloc : ∀ s ∈ Icc (t - r ^ 2) t,
      ∃ U : Set M, IsOpen U ∧ riemannianBallOf (I := I) (g' s) x r ⊆ U ∧
        ∀ y ∈ U, ∀ v w : TangentSpace I y,
          (g' s).inner y v w = (g s).inner y v w)
    (hvol : ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M (g t) (riemannianBallOf (I := I) (g t) x r)) :
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M (g' t) (riemannianBallOf (I := I) (g' t) x r) := by
  have hball : riemannianBallOf (I := I) (g t) x r ⊆
      riemannianBallOf (I := I) (g' t) x r := by
    intro y hy
    exact lt_of_le_of_lt
      (edistOf_mono (I := I) (g' t) (g t) (fun z v => hle t
        ⟨by linarith [sq_nonneg r], le_rfl⟩ z v) x y) hy
  let B : Set M := riemannianBallOf (I := I) (g t) x r
  let B' : Set M := riemannianBallOf (I := I) (g' t) x r
  have ht : t ∈ Icc (t - r ^ 2) t := ⟨by linarith [sq_nonneg r], le_rfl⟩
  have hsubset : B ⊆ B' := hball
  have hmeas : MeasurableSet B := (Metric.isOpen_riemannianBallOf (I := I) (g t) x r).measurableSet
  obtain ⟨U, hU, hUball, heq⟩ := hloc t ht
  have hBU : B ⊆ U := fun y hy => hUball (hsubset hy)
  have hvol' : riemannianVolumeMeasure I M (g t) B =
      riemannianVolumeMeasure I M (g' t) B := by
    exact (DifferentialGeometry.Geometry.Comparison.Volume.riemannianVolumeMeasure_apply_eq_of_inner_eqOn
      (I := I) (M := M) (g' t) (g t) hmeas (fun y hy v =>
        heq y (hBU hy) v v)).symm
  calc
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E
        ≤ riemannianVolumeMeasure I M (g t) B := hvol
    _ = riemannianVolumeMeasure I M (g' t) B := hvol'
    _ ≤ riemannianVolumeMeasure I M (g' t) B' := measure_mono hsubset

omit [SigmaCompactSpace M] in
theorem metricFamilyRmControlledOnParabolicBall_of_metricComparison
    (g g' : ℝ → SmoothRiemannianMetric I M) {t : ℝ} {x : M} {r : ℝ}
    (hle : ∀ s ∈ Icc (t - r ^ 2) t, ∀ y : M, ∀ v : TangentSpace I y,
      (g' s).inner y v v ≤ (g s).inner y v v)
    (hloc : ∀ s ∈ Icc (t - r ^ 2) t,
      ∃ U : Set M, IsOpen U ∧ riemannianBallOf (I := I) (g' s) x r ⊆ U ∧
        ∀ y ∈ U, ∀ v w : TangentSpace I y,
          (g' s).inner y v w = (g s).inner y v w)
    (h : metricFamilyRmControlledOnParabolicBall g' t x r) :
    metricFamilyRmControlledOnParabolicBall g t x r := by
  intro s hs y hy
  have hball : riemannianBallOf (I := I) (g s) x r ⊆
      riemannianBallOf (I := I) (g' s) x r := by
    intro z hz
    exact lt_of_le_of_lt
      (edistOf_mono (I := I) (g' s) (g s) (fun w v => hle s hs w v) x z) hz
  obtain ⟨U, hU, hUball, heq⟩ := hloc s hs
  have hyU : y ∈ U := hUball (hball hy)
  have hmetric : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace I z,
      (g s).inner z v w = (g' s).inner z v w := by
    filter_upwards [hU.mem_nhds hyU] with z hz v w
    exact (heq z hz v w).symm
  have hnorm : Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g s) y =
      Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g' s) y :=
    Curvature.CurvatureOperator.Derivatives.curvDerivNormSq_eq_of_metric_eventuallyEq
      (g s) (g' s) y hmetric 0
  rw [hnorm]
  exact h s hs y (hball hy)

omit [SigmaCompactSpace M] in
theorem spatialMetricFamilyRmControlledOnBall_of_metricComparison
    (g g' : ℝ → SmoothRiemannianMetric I M) {t : ℝ} {x : M} {r : ℝ}
    (hle : ∀ y : M, ∀ v : TangentSpace I y,
      (g' t).inner y v v ≤ (g t).inner y v v)
    (hloc : ∃ U : Set M, IsOpen U ∧ riemannianBallOf (I := I) (g' t) x r ⊆ U ∧
      ∀ y ∈ U, ∀ v w : TangentSpace I y,
        (g' t).inner y v w = (g t).inner y v w)
    (h : spatialMetricFamilyRmControlledOnBall g' t x r) :
    spatialMetricFamilyRmControlledOnBall g t x r := by
  intro y hy
  have hball : riemannianBallOf (I := I) (g t) x r ⊆
      riemannianBallOf (I := I) (g' t) x r := by
    intro z hz
    exact lt_of_le_of_lt
      (edistOf_mono (I := I) (g' t) (g t) (fun w v => hle w v) x z) hz
  obtain ⟨U, hU, hUball, heq⟩ := hloc
  have hyU : y ∈ U := hUball (hball hy)
  have hmetric : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace I z,
      (g t).inner z v w = (g' t).inner z v w := by
    filter_upwards [hU.mem_nhds hyU] with z hz v w
    exact (heq z hz v w).symm
  have hnorm : Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g t) y =
      Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g' t) y :=
    Curvature.CurvatureOperator.Derivatives.curvDerivNormSq_eq_of_metric_eventuallyEq
      (g t) (g' t) y hmetric 0
  rw [hnorm]
  exact h y (hball hy)

theorem kappaNoncollapsedBelowScale_of_metricComparison
    (g g' : ℝ → SmoothRiemannianMetric I M) {kappa rho : ℝ} (T : Set ℝ := univ)
    (h : kappaNoncollapsedBelowScaleFrom g kappa rho T)
    (hle : metricFormLeOnParabolicBalls g' g rho T)
    (hloc : metricEqOnNeighborhoodsOfParabolicBalls g g' rho T) :
    kappaNoncollapsedBelowScaleFrom g' kappa rho T := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro t x r hr hrle hsub hcontrolled
  have hT : t ∈ T := hsub ⟨by linarith [sq_nonneg r], le_rfl⟩
  have hball : ∀ s ∈ Icc (t - r ^ 2) t,
      riemannianBallOf (I := I) (g s) x r ⊆ riemannianBallOf (I := I) (g' s) x r := by
    intro s hs y hy
    exact lt_of_le_of_lt
      (edistOf_mono (I := I) (g' s) (g s)
        (fun z v => hle t hT r hr hrle s hs z v) x y) hy
  have hcontrolled' : metricFamilyRmControlledOnParabolicBall g t x r := by
    intro s hs y hy
    obtain ⟨U, hU, hUball, heq⟩ := hloc t hT x r hr hrle s hs
    have hyU : y ∈ U := hUball (hball s hs hy)
    have hmetric : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace I z,
        (g s).inner z v w = (g' s).inner z v w := by
      filter_upwards [hU.mem_nhds hyU] with z hz v w
      exact (heq z hz v w).symm
    have hnorm : Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g s) y =
        Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g' s) y :=
      Curvature.CurvatureOperator.Derivatives.curvDerivNormSq_eq_of_metric_eventuallyEq
        (g s) (g' s) y hmetric 0
    rw [hnorm]
    exact hcontrolled s hs y (hball s hs hy)
  have hvolume := h.2.2 t x r hr hrle hsub hcontrolled'
  exact volume_lower_of_metricComparison g g'
    (fun s hs y v => hle t hT r hr hrle s hs y v)
    (fun s hs => hloc t hT x r hr hrle s hs) hvolume

theorem spatiallyKappaNoncollapsedBelowScale_of_metricComparison
    (g g' : ℝ → SmoothRiemannianMetric I M) {kappa rho : ℝ} (T : Set ℝ := univ)
    (h : spatiallyKappaNoncollapsedBelowScaleFrom g kappa rho T)
    (hle : metricFormLeOnParabolicBalls g' g rho T)
    (hloc : metricEqOnNeighborhoodsOfParabolicBalls g g' rho T) :
    spatiallyKappaNoncollapsedBelowScaleFrom g' kappa rho T := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro t x r hr hrle hT hcontrolled
  have ht : t ∈ Icc (t - r ^ 2) t := ⟨by linarith [sq_nonneg r], le_rfl⟩
  have hball : riemannianBallOf (I := I) (g t) x r ⊆
      riemannianBallOf (I := I) (g' t) x r := by
    intro y hy
    exact lt_of_le_of_lt
      (edistOf_mono (I := I) (g' t) (g t)
        (fun z v => hle t hT r hr hrle t ht z v) x y) hy
  have hcontrolled' : spatialMetricFamilyRmControlledOnBall g t x r := by
    intro y hy
    obtain ⟨U, hU, hUball, heq⟩ := hloc t hT x r hr hrle t ht
    have hyU : y ∈ U := hUball (hball hy)
    have hmetric : ∀ᶠ z in 𝓝 y, ∀ v w : TangentSpace I z,
        (g t).inner z v w = (g' t).inner z v w := by
      filter_upwards [hU.mem_nhds hyU] with z hz v w
      exact (heq z hz v w).symm
    have hnorm : Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g t) y =
        Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (g' t) y :=
      Curvature.CurvatureOperator.Derivatives.curvDerivNormSq_eq_of_metric_eventuallyEq
        (g t) (g' t) y hmetric 0
    rw [hnorm]
    exact hcontrolled y (hball hy)
  have hvolume := h.2.2 t x r hr hrle hT hcontrolled'
  exact volume_lower_of_metricComparison g g'
    (fun s hs y v => hle t hT r hr hrle s hs y v)
    (fun s hs => hloc t hT x r hr hrle s hs) hvolume

end DifferentialGeometry.Geometry.Comparison
