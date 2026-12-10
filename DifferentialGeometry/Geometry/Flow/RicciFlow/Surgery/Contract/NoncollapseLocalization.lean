module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
public import DifferentialGeometry.Geometry.Measure.MetricComparison
public import DifferentialGeometry.Geometry.Comparison.Noncollapsing
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
import all DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.Riemannian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

end DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.RicciFlow.Surgery.Contract

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem rmNormSq_eq_of_metric_eventuallyEq (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {s : Real} {x : M}
    (hmetric : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      (S.metric s).inner y v w = (S'.metric s).inner y v w) :
    Noncollapsing.FlowMetricBall.rmNormSq S' s x = Noncollapsing.FlowMetricBall.rmNormSq S s x := by
  have hmetric' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      (S'.metric s).inner y v w = (S.metric s).inner y v w := by
    filter_upwards [hmetric] with y hy v w
    exact (hy v w).symm
  have h := DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvDerivNormSq_eq_of_metric_eventuallyEq
    (S'.metric s) (S.metric s) x hmetric' 0
  change normSq0S (I := I) (S'.metric s) x 4
      (Geometry.Curvature.metricRm04 (I := I) (S'.metric s) x) =
    normSq0S (I := I) (S.metric s) x 4
      (Geometry.Curvature.metricRm04 (I := I) (S.metric s) x) at h
  simpa only [Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
    Geometry.Curvature.metricRm04_apply] using h

end DifferentialGeometry.RicciFlow.Surgery.Contract

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceNoncollapseLocalization : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_congr_of_inner_eqOn (g g' : SmoothRiemannianMetric I M)
    {K : Set M} (hK : MeasurableSet K)
    (heq : ∀ x ∈ K, ∀ v w : TangentSpace I x, g'.inner x v w = g.inner x v w) :
    riemannianVolumeMeasure (I := I) (M := M) g' K =
      riemannianVolumeMeasure (I := I) (M := M) g K := by
  refine le_antisymm ?_ ?_
  · have h := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
      (I := I) (M := M) g g' (C := 1) one_pos hK fun x hx v => by
        rw [heq x hx v v, one_mul]
    simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using h
  · have h := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
      (I := I) (M := M) g' g (C := 1) one_pos hK fun x hx v => by
        rw [← heq x hx v v, one_mul]
    simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using h

end DifferentialGeometry

namespace DifferentialGeometry
namespace RicciFlow
namespace Surgery

open DifferentialGeometry.RicciFlow.Perelman

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

local instance instMeasurableSpaceNoncollapseLocalization2 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem Contract.setAt_eq_of_eqOn_closedBall (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hcenter : B'.center = B.center) (hradius : B'.radius = B.radius) {s : Real} {W : Set M}
    (hW : riemannianClosedBallOf (I := I) (S.metric s) B.center B.radius ⊆ W)
    (heq : ∀ z ∈ W, ∀ v w : TangentSpace I z,
      (S'.metric s).inner z v w = (S.metric s).inner z v w)
    (hle : ∀ (z : M) (v : TangentSpace I z),
      (S.metric s).inner z v v ≤ (S'.metric s).inner z v v) :
    B'.setAt s = B.setAt s := by
  simpa only [Noncollapsing.FlowMetricBall.setAt, riemannianBallOf, hcenter, hradius] using
    riemannianBallOf_eq_of_eqOn_closedBall (I := I) (S.metric s) (S'.metric s)
      hW heq hle

theorem Contract.volume_eq_of_inner_eqOn (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hset : B'.set = B.set) (hmeas : MeasurableSet B.set)
    (heq : ∀ x ∈ B.set, ∀ v w : TangentSpace I x,
      (S'.metric (t : Real)).inner x v w = (S.metric (t : Real)).inner x v w) :
    B'.volume = B.volume := by
  unfold Noncollapsing.FlowMetricBall.volume
  rw [Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, hset]
  exact riemannianVolumeMeasure_congr_of_inner_eqOn (I := I) (M := M)
    (S.metric (t : Real)) (S'.metric (t : Real)) hmeas heq

theorem Contract.volume_le_of_metric_agreesOn (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hsubset : B.set ⊆ B'.set)
    (heq : ∀ x ∈ B.set, ∀ v w : TangentSpace I x,
      (S'.metric (t : Real)).inner x v w = (S.metric (t : Real)).inner x v w) :
    B.volume ≤ B'.volume := by
  have hmeas : MeasurableSet B.set := by
    have hopen : IsOpen (riemannianBallOf (I := I) (S.metric (t : Real)) B.center
        B.radius) := Geometry.Metric.isOpen_riemannianBallOf (I := I) (S.metric (t : Real)) B.center
      B.radius
    simpa only [Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using
      hopen.measurableSet
  have hvol_eq : riemannianVolumeMeasure (I := I) (M := M) (S.metric (t : Real)) B.set =
      riemannianVolumeMeasure (I := I) (M := M) (S'.metric (t : Real)) B.set := by
    rw [← riemannianVolumeMeasure_congr_of_inner_eqOn (I := I) (M := M)
      (S.metric (t : Real)) (S'.metric (t : Real)) hmeas heq]
  have hmono : riemannianVolumeMeasure (I := I) (M := M) (S'.metric (t : Real)) B.set ≤
      riemannianVolumeMeasure (I := I) (M := M) (S'.metric (t : Real)) B'.set :=
    MeasureTheory.measure_mono (by simpa only [Noncollapsing.FlowMetricBall.set] using hsubset)
  unfold Noncollapsing.FlowMetricBall.volume
  rw [Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric]
  exact hvol_eq.le.trans hmono

omit [SigmaCompactSpace M] in
theorem isRmControlled_of_setAt_subset_of_rmNormSq_eq
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {t : D.FlowTime}
    (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t)
    (hradius : B'.radius = B.radius) (hB : B.IsRmControlled)
    (hset : ∀ s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real), B'.setAt s ⊆ B.setAt s)
    (hnorm : ∀ s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real), ∀ x ∈ B'.setAt s,
      Noncollapsing.FlowMetricBall.rmNormSq S' s x = Noncollapsing.FlowMetricBall.rmNormSq S s x) :
    B'.IsRmControlled := by
  refine ⟨?_, ?_⟩
  · simpa only [hradius] using hB.1
  · intro s hs x hx
    have hs' : s ∈ Set.Icc ((t : Real) - B.radius ^ 2) (t : Real) := by
      simpa only [hradius] using hs
    rw [hradius, hnorm s hs' x hx]
    exact hB.2 s hs' x (hset s hs' hx)

theorem isKappaNoncollapsed_of_volume_le (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {t : D.FlowTime} (B : Noncollapsing.FlowMetricBall S t) (B' : Noncollapsing.FlowMetricBall S' t) {kappa : Real}
    (hradius : B'.radius = B.radius) (hvol : B.volume ≤ B'.volume)
    (h : B.IsKappaNoncollapsed kappa) : B'.IsKappaNoncollapsed kappa := by
  obtain ⟨hk, hle⟩ := h
  refine ⟨hk, ?_⟩
  rw [hradius]
  exact hle.trans hvol

def surgeryRegionAgreesOnParabolicBalls (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (rho : Real) : Prop :=
  ∀ (t : D.FlowTime) (B' : Noncollapsing.FlowMetricBall S' t), B'.radius ≤ rho →
    ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real),
      ∃ U : Set M, IsOpen U ∧ B'.setAt s ⊆ U ∧
        ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (S'.metric s).inner x v w = (S.metric s).inner x v w

def metricDomination (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (rho : Real) : Prop :=
  ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
    ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x (v : TangentSpace I x),
      (S'.metric s).inner x v v ≤ (S.metric s).inner x v v

def isSurgeryNoncollapsingStep (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (rho : Real) : Prop :=
  metricDomination S S' D rho ∧ surgeryRegionAgreesOnParabolicBalls S S' D rho

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep.metricDomination {S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {rho : Real} (h : isSurgeryNoncollapsingStep S S' D rho) : Surgery.metricDomination S S' D rho :=
  h.1

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep.agrees {S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {rho : Real} (h : isSurgeryNoncollapsingStep S S' D rho) :
    surgeryRegionAgreesOnParabolicBalls S S' D rho :=
  h.2


omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem surgeryRegionAgreesOnParabolicBalls_self (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (rho : Real) : surgeryRegionAgreesOnParabolicBalls S S D rho :=
  fun _ _ _ _ _ => ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun _ _ _ _ => rfl⟩

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem metricDomination_self (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (rho : Real) :
    metricDomination S S D rho :=
  fun _ _ _ _ _ _ _ _ => le_rfl

omit [FiniteDimensional Real E] [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M] in
theorem isSurgeryNoncollapsingStep_self (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (rho : Real) :
    isSurgeryNoncollapsingStep S S D rho :=
  ⟨metricDomination_self S rho, surgeryRegionAgreesOnParabolicBalls_self S rho⟩


private theorem volume_eq_riemannianVolumeMeasure (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : D.FlowTime) (B : Noncollapsing.FlowMetricBall S t) :
    B.volume = riemannianVolumeMeasure I M (S.metric (t : Real))
      (riemannianBallOf (I := I) (S.metric (t : Real)) B.center B.radius) := by
  rw [Noncollapsing.FlowMetricBall.volume, Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric]
  rfl

omit [SigmaCompactSpace M] in
private theorem rmNormSq_eq_curvDerivNormSq (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (s : Real) (x : M) :
    Noncollapsing.FlowMetricBall.rmNormSq S s x =
      DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.curvDerivNormSq 0 (S.metric s) x := by
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric s) x 4
      (Geometry.Curvature.metricRm04 (I := I) (S.metric s) x) =
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric s) x 4
      (Geometry.Curvature.metricRm04 (I := I) (S.metric s) x)
  rfl

private theorem kappaNoncollapsedBelowScaleFrom_of_kappa
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {kappa rho : Real}
    (h : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho) (hkappa : 0 < kappa) :
    Geometry.Comparison.kappaNoncollapsedBelowScaleFrom
      S.metric kappa rho D.carrier := by
  refine ⟨h.1, hkappa, ?_⟩
  intro t x r hr hrle hsub hcontrolled
  have ht : t ∈ D.carrier := hsub ⟨by linarith [sq_nonneg r], le_rfl⟩
  let tD : D.FlowTime := ⟨t, ht⟩
  let B : Noncollapsing.FlowMetricBall S tD := ⟨x, r, hr⟩
  have hB : B.IsRmControlled := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact hsub (by simpa [tD, B] using hs)
    · intro s hs y hy
      have hc := hcontrolled s (by simpa [tD, B] using hs) y
        (by simpa [B, Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hy)
      rw [rmNormSq_eq_curvDerivNormSq]
      simpa [B] using hc
  have hk := h.2 tD B hrle hB
  obtain ⟨_, hkvol⟩ := hk
  rw [volume_eq_riemannianVolumeMeasure] at hkvol
  simpa only [B, tD] using hkvol

private theorem kappaNoncollapsedBelowScale_of_kappaFrom
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {kappa rho : Real}
    (h : Geometry.Comparison.kappaNoncollapsedBelowScaleFrom
      S.metric kappa rho D.carrier) :
    Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho := by
  refine ⟨h.1, ?_⟩
  intro t B hr hB
  have hcontrolled : Geometry.Comparison.metricFamilyRmControlledOnParabolicBall
      S.metric (t : Real) B.center B.radius := by
    intro s hs y hy
    have hc := hB.2 s hs y hy
    rw [rmNormSq_eq_curvDerivNormSq] at hc
    simpa using hc
  have hv := h.2.2 (t : Real) B.center B.radius B.radius_pos hr hB.1 hcontrolled
  refine ⟨h.2.1, ?_⟩
  rw [volume_eq_riemannianVolumeMeasure]
  exact hv

private theorem spatiallyKappaNoncollapsedBelowScaleFrom_of_spatiallyKappa
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {kappa rho : Real}
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho) (hkappa : 0 < kappa) :
    Geometry.Comparison.spatiallyKappaNoncollapsedBelowScaleFrom
      S.metric kappa rho D.carrier := by
  refine ⟨h.1, hkappa, ?_⟩
  intro t x r hr hrle ht hcontrolled
  let tD : D.FlowTime := ⟨t, ht⟩
  let B : Noncollapsing.FlowMetricBall S tD := ⟨x, r, hr⟩
  have hB : B.IsSpatiallyRmControlled := by
    intro y hy
    dsimp only [B, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] at hy
    have hc := hcontrolled y hy
    rw [rmNormSq_eq_curvDerivNormSq]
    simpa [B] using hc
  have hk := h.2 tD B hrle hB
  obtain ⟨_, hkvol⟩ := hk
  rw [volume_eq_riemannianVolumeMeasure] at hkvol
  simpa only [B, tD] using hkvol

private theorem spatiallyKappaNoncollapsedBelowScale_of_spatiallyKappaFrom
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {kappa rho : Real}
    (h : Geometry.Comparison.spatiallyKappaNoncollapsedBelowScaleFrom
      S.metric kappa rho D.carrier) :
    SpatiallyKappaNoncollapsedBelowScale S D kappa rho := by
  refine ⟨h.1, ?_⟩
  intro t B hr hB
  have hcontrolled : Geometry.Comparison.spatialMetricFamilyRmControlledOnBall
      S.metric (t : Real) B.center B.radius := by
    intro y hy
    have hc := hB y hy
    rw [rmNormSq_eq_curvDerivNormSq] at hc
    simpa using hc
  have hv := h.2.2 (t : Real) B.center B.radius B.radius_pos hr t.2 hcontrolled
  refine ⟨h.2.1, ?_⟩
  rw [volume_eq_riemannianVolumeMeasure]
  exact hv

theorem kappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho : Real)
    (h : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho)
    (hle : ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x (v : TangentSpace I x),
        (S'.metric s).inner x v v ≤ (S.metric s).inner x v v)
    (havoid : surgeryRegionAgreesOnParabolicBalls S S' D rho) :
    Noncollapsing.KappaNoncollapsedBelowScale S' D kappa rho := by
  refine ⟨h.1, ?_⟩
  intro t B' hr hB'
  let B : Noncollapsing.FlowMetricBall S t := ⟨B'.center, B'.radius, B'.radius_pos⟩
  have hctrl' : Geometry.Comparison.metricFamilyRmControlledOnParabolicBall
      S'.metric t B'.center B'.radius := by
    intro s hs y hy
    have hy' : y ∈ B'.setAt s := by
      simpa [Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hy
    have hc := hB'.2 s hs y hy'
    rw [rmNormSq_eq_curvDerivNormSq] at hc
    simpa using hc
  have hloc_s : ∀ s ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real),
      ∃ U : Set M, IsOpen U ∧ riemannianBallOf (I := I) (S'.metric s) B'.center B'.radius ⊆ U ∧
        ∀ y ∈ U, ∀ v w : TangentSpace I y,
          (S'.metric s).inner y v w = (S.metric s).inner y v w := by
    intro s hs
    obtain ⟨U, hU, hball, heq⟩ := havoid t B' hr s hs
    exact ⟨U, hU, by simpa [Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hball, heq⟩
  have hctrl : Geometry.Comparison.metricFamilyRmControlledOnParabolicBall
      S.metric t B'.center B'.radius :=
    Geometry.Comparison.metricFamilyRmControlledOnParabolicBall_of_metricComparison
      S.metric S'.metric
      (hle := fun s hs y v => hle t B'.radius B'.radius_pos hr s hs y v)
      hloc_s hctrl'
  have hB : B.IsRmControlled := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact hB'.1 (by simpa only [B] using hs)
    · intro s hs y hy
      have hc := hctrl s (by simpa only [B] using hs) y
        (by simpa [B, Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hy)
      rw [rmNormSq_eq_curvDerivNormSq]
      simpa only [B] using hc
  have hkappa : 0 < kappa := (h.2 t B hr hB).1
  have hfrom := kappaNoncollapsedBelowScaleFrom_of_kappa S h hkappa
  have hle' : Geometry.Comparison.metricFormLeOnParabolicBalls
      S'.metric S.metric rho D.carrier :=
    fun t ht r hr hrle s hs y v => hle ⟨t, ht⟩ r hr hrle s hs y v
  have hloc' : Geometry.Comparison.metricEqOnNeighborhoodsOfParabolicBalls
      S.metric S'.metric rho D.carrier := by
    intro t ht x r hr hrle s hs
    obtain ⟨U, hU, hball, heq⟩ := havoid ⟨t, ht⟩ ⟨x, r, hr⟩ hrle s hs
    exact ⟨U, hU, by simpa [Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hball, heq⟩
  have hgen := Geometry.Comparison.kappaNoncollapsedBelowScale_of_metricComparison
    S.metric S'.metric (T := D.carrier) hfrom hle' hloc'
  exact (kappaNoncollapsedBelowScale_of_kappaFrom S' hgen).2 t B' hr hB'

theorem kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho : Real)
    (h : Noncollapsing.KappaNoncollapsedBelowScale S D kappa rho)
    (hstep : isSurgeryNoncollapsingStep S S' D rho) :
    Noncollapsing.KappaNoncollapsedBelowScale S' D kappa rho :=
  kappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls S S' kappa rho h
    hstep.1 hstep.2

theorem spatiallyKappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho : Real)
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho)
    (hle : ∀ (t : D.FlowTime) (r : Real), 0 < r → r ≤ rho →
      ∀ s ∈ Set.Icc ((t : Real) - r ^ 2) (t : Real), ∀ x (v : TangentSpace I x),
        (S'.metric s).inner x v v ≤ (S.metric s).inner x v v)
    (havoid : surgeryRegionAgreesOnParabolicBalls S S' D rho) :
    SpatiallyKappaNoncollapsedBelowScale S' D kappa rho := by
  refine ⟨h.1, ?_⟩
  intro t B' hr hB'
  let B : Noncollapsing.FlowMetricBall S t := ⟨B'.center, B'.radius, B'.radius_pos⟩
  have hctrl' : Geometry.Comparison.spatialMetricFamilyRmControlledOnBall
      S'.metric t B'.center B'.radius := by
    intro y hy
    have hy' : y ∈ B'.set := by
      simpa [Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hy
    have hc := hB' y hy'
    rw [rmNormSq_eq_curvDerivNormSq] at hc
    simpa using hc
  have ht : (t : Real) ∈ Set.Icc ((t : Real) - B'.radius ^ 2) (t : Real) :=
    ⟨by linarith [sq_nonneg B'.radius], le_rfl⟩
  have hloc_s : ∃ U : Set M, IsOpen U ∧
      riemannianBallOf (I := I) (S'.metric t) B'.center B'.radius ⊆ U ∧
        ∀ y ∈ U, ∀ v w : TangentSpace I y,
          (S'.metric t).inner y v w = (S.metric t).inner y v w := by
    obtain ⟨U, hU, hball, heq⟩ := havoid t B' hr t ht
    exact ⟨U, hU, by simpa [Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hball, heq⟩
  have hctrl : Geometry.Comparison.spatialMetricFamilyRmControlledOnBall
      S.metric t B'.center B'.radius :=
    Geometry.Comparison.spatialMetricFamilyRmControlledOnBall_of_metricComparison
      S.metric S'.metric
      (hle := fun y v => hle t B'.radius B'.radius_pos hr t ht y v)
      hloc_s hctrl'
  have hB : B.IsSpatiallyRmControlled := by
    intro y hy
    have hc := hctrl y (by
      simpa [B, Noncollapsing.FlowMetricBall.set, Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hy)
    rw [rmNormSq_eq_curvDerivNormSq]
    simpa only [B] using hc
  have hkappa : 0 < kappa := (h.2 t B hr hB).1
  have hfrom := spatiallyKappaNoncollapsedBelowScaleFrom_of_spatiallyKappa S h hkappa
  have hle' : Geometry.Comparison.metricFormLeOnParabolicBalls
      S'.metric S.metric rho D.carrier :=
    fun t ht r hr hrle s hs y v => hle ⟨t, ht⟩ r hr hrle s hs y v
  have hloc' : Geometry.Comparison.metricEqOnNeighborhoodsOfParabolicBalls
      S.metric S'.metric rho D.carrier := by
    intro t ht x r hr hrle s hs
    obtain ⟨U, hU, hball, heq⟩ := havoid ⟨t, ht⟩ ⟨x, r, hr⟩ hrle s hs
    exact ⟨U, hU, by simpa [Noncollapsing.FlowMetricBall.setAt, riemannianBallOf] using hball, heq⟩
  have hgen := Geometry.Comparison.spatiallyKappaNoncollapsedBelowScale_of_metricComparison
    S.metric S'.metric (T := D.carrier) hfrom hle' hloc'
  exact (spatiallyKappaNoncollapsedBelowScale_of_spatiallyKappaFrom S' hgen).2 t B' hr hB'

theorem spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa rho : Real)
    (h : SpatiallyKappaNoncollapsedBelowScale S D kappa rho)
    (hstep : isSurgeryNoncollapsingStep S S' D rho) :
    SpatiallyKappaNoncollapsedBelowScale S' D kappa rho :=
  spatiallyKappaNoncollapsedBelowScale_of_surgeryRegionAgreesOnParabolicBalls S S' kappa rho h
    hstep.1 hstep.2

theorem noLocalCollapsing_of_isSurgeryNoncollapsingStep
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (rho : Real)
    (h : Noncollapsing.NoLocalCollapsing S D rho) (hstep : isSurgeryNoncollapsingStep S S' D rho) :
    Noncollapsing.NoLocalCollapsing S' D rho := by
  obtain ⟨kappa, hkappa, hbelow⟩ := h
  exact ⟨kappa, hkappa,
    kappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho hbelow hstep⟩

theorem spatialNoLocalCollapsing_of_isSurgeryNoncollapsingStep
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (rho : Real)
    (h : SpatialNoLocalCollapsing S D rho) (hstep : isSurgeryNoncollapsingStep S S' D rho) :
    SpatialNoLocalCollapsing S' D rho := by
  obtain ⟨kappa, hkappa, hbelow⟩ := h
  exact ⟨kappa, hkappa,
    spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho hbelow hstep⟩

end Surgery
end RicciFlow
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Surgery.Contract

open DifferentialGeometry.RicciFlow.Surgery

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem recenteredSource_inputs_of_isSurgeryNoncollapsingStep
    (S S' : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {Hd s B eps kappa rho : Real} (hB : 2 < B)
    (hs : s ∈ Set.Icc (-Hd) 0)
    (hwindow : Set.Icc (-Hd) 0 ⊆ D.carrier)
    {Phi : Real → Real}
    (hpinch : DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative
      (I := I) (M := M) S' (Set.Icc (-Hd) 0) Phi)
    (hnc : DifferentialGeometry.RicciFlow.Perelman.SpatiallyKappaNoncollapsedBelowScale
      (I := I) S D kappa rho)
    (hstep : isSurgeryNoncollapsingStep S S' D rho)
    (hgood : ∀ (x : M) (t : Real), t ∈ Set.Icc (-Hd) 0 →
      2 ≤ S'.scalar t x → Perelman.CanonicalNeighborhood.IsGoodPoint.{u, uE, uH} (I := I) eps kappa S' D x t)
    {w : M} (hw : S'.scalar s w = B) :
    let hBpos : 0 < B := lt_trans (by norm_num : (0 : Real) < 2) hB
    let SR := DifferentialGeometry.RicciFlow.parabolicSolution S' s B hBpos
    SR.scalar 0 w = 1 ∧
      Perelman.CanonicalNeighborhood.IsGoodPoint.{u, uE, uH} (I := I) eps kappa SR (DifferentialGeometry.RicciFlow.parabolicInterval D s B (hwindow hs)) w 0 ∧
      Set.Icc (-(B * (Hd + s))) 0 ⊆
        (DifferentialGeometry.RicciFlow.parabolicInterval D s B (hwindow hs)).carrier ∧
      (∀ (x : M) (u : Real), u ∈ Set.Icc (-(B * (Hd + s))) 0 →
        2 ≤ SR.scalar u x → Perelman.CanonicalNeighborhood.IsGoodPoint.{u, uE, uH} (I := I) eps kappa SR (DifferentialGeometry.RicciFlow.parabolicInterval D s B (hwindow hs)) x u) ∧
      DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative (I := I) (M := M) SR
        (Set.Icc (-(B * (Hd + s))) 0)
        (DifferentialGeometry.Analysis.rescalePinchingFunction B Phi) ∧
      DifferentialGeometry.RicciFlow.Perelman.SpatiallyKappaNoncollapsedBelowScale
        (I := I) SR (DifferentialGeometry.RicciFlow.parabolicInterval D s B (hwindow hs)) kappa (Real.sqrt B * rho) :=
  Perelman.CanonicalNeighborhood.recenteredSource_inputs S' hB hs hwindow hpinch
    (spatiallyKappaNoncollapsedBelowScale_of_isSurgeryNoncollapsingStep S S' kappa rho hnc hstep)
    hgood hw

end DifferentialGeometry.RicciFlow.Surgery.Contract
