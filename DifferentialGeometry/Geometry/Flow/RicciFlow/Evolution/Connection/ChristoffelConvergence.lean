module

public import DifferentialGeometry.Analysis.Calculus.Derivative.EndpointIntegrableLimit
public import DifferentialGeometry.Analysis.Calculus.Derivative.EndpointSpatialDerivative
public import DifferentialGeometry.Geometry.Connection.LeviCivita.DifferenceContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.ClosedInterval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialIntegrability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.CoordinateBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.CoordinateEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.CoordinateConvergence
public import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.ConnectionLimits
public import DifferentialGeometry.Topology.Manifold.ChartNeighborhood
public import DifferentialGeometry.Analysis.FiniteSum.LipschitzBound
import all DifferentialGeometry.Geometry.TensorField.Defs

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates
open scoped _root_.Topology _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_tendstoUniformlyOn_chartChristoffel_right_endpoint
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (R : SmoothRiemannianMetric I M) (α : M)
    {a b B KShi : ℝ} (hab : a < b) (hregular : Ioo a b ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) α)
    {U : Set E} (hU : U ⊆ (extChartAt I α).target)
    (hUK : MapsTo (extChartAt I α).symm U K)
    (hmetric : ∀ t ∈ Icc a b, MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 1 KShi)
    (i j k : Fin (Module.finrank ℝ E)) :
    ∃ Γ : E → ℝ, TendstoUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k)
      Γ (𝓝[Ioo a b] b) U := by
  classical
  obtain ⟨C, _, hC⟩ := exists_bound_christoffel_evolution_rhs_on_compact
    R α hK hchart a b B KShi
  let γ := fun t x p q r => Connection.christoffelSymbolInFrame (S.connection t)
    (coordinateFrameAt (I := I) α) (coordinateFrameAt_isLocalFrame_one α) x p q r
  have hLip : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ x ∈ K, ∀ p q r,
      |γ s x p q r - γ t x p q r| ≤ C * |s - t| := by
    intro s hs t ht x hx p q r
    have hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (fun v => γ v x p q r) u := by
      intro u hu
      exact (christoffel_hasDerivAt_of_solution S hS α ⟨u, hregular hu⟩
        (hchart hx) p q r).differentiableAt
    have hbound : ∀ u ∈ Ioo a b, ‖deriv (fun v => γ v x p q r) u‖ ≤ C := by
      intro u hu
      rw [(christoffel_hasDerivAt_of_solution S hS α ⟨u, hregular hu⟩
        (hchart hx) p q r).deriv]
      exact hC S hmetric hShi u ⟨hu.1.le, hu.2.le⟩ x hx p q r
    simpa only [Real.norm_eq_abs] using
      (convex_Ioo a b).norm_image_sub_le_of_norm_deriv_le hdiff hbound ht hs
  let c := fun p q r =>
    (Module.finBasis ℝ E).repr (Multilinear.Coordinates.chartModelBasis E j) p *
      (Module.finBasis ℝ E).repr (Multilinear.Coordinates.chartModelBasis E i) q *
        (Multilinear.Coordinates.chartModelBasis E).repr (Module.finBasis ℝ E r) k
  have hbridge : ∀ t y, y ∈ U →
      DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k y =
        ∑ p, ∑ q, ∑ r, c p q r * γ t ((extChartAt I α).symm y) q p r := by
    intro t y hy
    have h := DifferentialGeometry.Geometry.Connection.ChartBridge.chartChristoffel_eq_sum_coordinateFrame (S.metric t) α
      (hchart (hUK hy)) i j k
    rw [(extChartAt I α).right_inv (hU hy)] at h
    exact h
  apply exists_tendstoUniformlyOn_right_endpoint_of_time_lipschitz
    (C := (∑ p, ∑ q, ∑ r, |c p q r|) * C) hab
  intro s hs t ht y hy
  rw [Real.dist_eq, hbridge s y hy, hbridge t y hy]
  exact (DifferentialGeometry.Analysis.abs_sum_sub_sum_le_of_abs_sub_le c
    (fun p q r => γ s ((extChartAt I α).symm y) q p r)
    (fun p q r => γ t ((extChartAt I α).symm y) q p r)
    (fun p q r => hLip s hs t ht _ (hUK hy) q p r)).trans_eq (mul_assoc _ _ _).symm

private theorem tendstoUniformlyOn_chartChristoffel_right_endpoint_of_metric_convergence
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (R : SmoothRiemannianMetric I M) (α : M)
    {a b B KShi : ℝ} (hab : a < b) (hregular : Ioo a b ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) α)
    {U : Set E} (hU : IsOpen U) (hUchart : U ⊆ interior (extChartAt I α).target)
    (hUK : MapsTo (extChartAt I α).symm U K)
    (hmetric : ∀ t ∈ Icc a b, MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 1 KShi)
    (hgram : ∀ i j, TendstoLocallyUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric t) α i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (S.metric b) α i j)
      (𝓝[Ioo a b] b) U)
    (i j k : Fin (Module.finrank ℝ E)) :
    TendstoUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k)
      (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric b) α i j k) (𝓝[Ioo a b] b) U := by
  classical
  let : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
  have hex := fun p q r => exists_tendstoUniformlyOn_chartChristoffel_right_endpoint
    S hS R α hab hregular hK hchart (hUchart.trans interior_subset) hUK hmetric hShi p q r
  choose Γ hΓ using hex
  have heq := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartChristoffel_limit_eq
    (fun t => S.metric t) (S.metric b) α hU hUchart Γ hgram
      (fun p q r => (hΓ p q r).tendstoLocallyUniformlyOn)
  exact (hΓ i j k).congr_right fun x hx => heq x hx i j k

theorem tendstoUniformlyOn_chartChristoffel_right_endpoint
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (R : SmoothRiemannianMetric I M) (α : M)
    {a b B KShi : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) α)
    {U : Set E} (hU : IsOpen U) (hUchart : U ⊆ interior (extChartAt I α).target)
    (hUK : MapsTo (extChartAt I α).symm U K)
    (hmetric : ∀ t ∈ Icc a b, MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 1 KShi)
    (i j k : Fin (Module.finrank ℝ E)) :
    TendstoUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k)
      (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric b) α i j k) (𝓝[Ioo a b] b) U := by
  apply tendstoUniformlyOn_chartChristoffel_right_endpoint_of_metric_convergence
    S hS R α hab hregular hK hchart hU hUchart hUK hmetric hShi
  intro p q
  have hShi₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 0 KShi :=
    fun n hn => hShi n (hn.trans (by decide))
  exact (tendstoUniformlyOn_chartGramOnE_right_endpoint S hS hab hcarrier hregular R α
    hK hchart hmetric hShi₀ hUK p q).tendstoLocallyUniformlyOn

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Coordinates DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Topology _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem exists_tendstoUniformlyOn_chartChristoffel_left_endpoint
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (R : SmoothRiemannianMetric I M) (α : M)
    {a b B : ℝ} (hab : a < b) (hregular : Ioo a b ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) α)
    {U : Set E} (hU : U ⊆ (extChartAt I α).target)
    (hUK : MapsTo (extChartAt I α).symm U K)
    (hmetric : ∀ t ∈ Ioo a b, MetricUniformEquivalentOn K R (S.metric t) B)
    (F : ℝ → ℝ) (hF : IntervalIntegrable F volume a b)
    (hRic : ∀ t ∈ Ioo a b, ∀ x ∈ K,
      Real.sqrt (normSq0S (S.metric t) x 3
        (Bounds.ricCovTower (S.metric t) (S.metric t) 1 x)) ≤ F t)
    (i j k : Fin (Module.finrank ℝ E)) :
    ∃ Γ : E → ℝ, TendstoUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k)
      Γ (𝓝[Ioo a b] a) U := by
  classical
  obtain ⟨C, hCnonneg, hC⟩ :=
    exists_bound_christoffel_evolution_rhs_by_nablaRic_on_compact R α hK hchart B
  let γ := fun t x p q r => Connection.christoffelSymbolInFrame (S.connection t)
    (coordinateFrameAt (I := I) α) (coordinateFrameAt_isLocalFrame_one α) x p q r
  let d := fun t x p q r => deriv (fun s => γ s x p q r) t
  have hd : ∀ t ∈ Ioo a b, ∀ x ∈ K, ∀ p q r,
      HasDerivAt (fun s => γ s x p q r) (d t x p q r) t := by
    intro t ht x hx p q r
    exact (christoffel_hasDerivAt_of_solution S hS α ⟨t, hregular ht⟩
      (hchart hx) p q r).differentiableAt.hasDerivAt
  have hb : ∀ t ∈ Ioo a b, ∀ x ∈ K, ∀ p q r,
      |d t x p q r| ≤ C * F t := by
    intro t ht x hx p q r
    have hder := christoffel_hasDerivAt_of_solution S hS α ⟨t, hregular ht⟩
      (hchart hx) p q r
    change |deriv (fun s => γ s x p q r) t| ≤ C * F t
    rw [hder.deriv]
    have hc := hC S t (hmetric t ht) x hx p q r
    rw [Real.norm_eq_abs] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (hRic t ht x hx) hCnonneg)
  let c := fun p q r =>
    (Module.finBasis ℝ E).repr (Multilinear.Coordinates.chartModelBasis E j) p *
      (Module.finBasis ℝ E).repr (Multilinear.Coordinates.chartModelBasis E i) q *
        (Multilinear.Coordinates.chartModelBasis E).repr (Module.finBasis ℝ E r) k
  have hbridge : ∀ t y, y ∈ U →
      DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k y =
        ∑ p, ∑ q, ∑ r, c p q r * γ t ((extChartAt I α).symm y) q p r := by
    intro t y hy
    have h := DifferentialGeometry.Geometry.Connection.ChartBridge.chartChristoffel_eq_sum_coordinateFrame (S.metric t) α
      (hchart (hUK hy)) i j k
    rw [(extChartAt I α).right_inv (hU hy)] at h
    exact h
  let D := fun t y => ∑ p, ∑ q, ∑ r,
    c p q r * d t ((extChartAt I α).symm y) q p r
  let L := ∑ p, ∑ q, ∑ r, |c p q r|
  apply exists_tendstoUniformlyOn_left_endpoint_of_integrable_deriv_bound hab
    (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k) D
    (fun t => (L * C) * F t)
  · intro t ht y hy
    rw [show (fun s => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric s) α i j k y) =
      (fun s => ∑ p, ∑ q, ∑ r, c p q r * γ s ((extChartAt I α).symm y) q p r) by
        funext s; exact hbridge s y hy]
    exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ =>
      HasDerivAt.fun_sum fun r _ => (hd t ht _ (hUK hy) q p r).const_mul (c p q r)
  · intro t ht y hy
    have h := DifferentialGeometry.Analysis.abs_sum_sub_sum_le_of_abs_sub_le c
      (fun p q r => d t ((extChartAt I α).symm y) q p r) (fun _ _ _ => 0)
      (fun p q r => by simpa only [sub_zero] using hb t ht _ (hUK hy) q p r)
    simpa only [D, L, mul_zero, Finset.sum_const_zero, sub_zero, Real.norm_eq_abs,
      mul_assoc] using h
  · exact hF.const_mul (L * C)

theorem tendstoUniformlyOn_chartChristoffel_left_endpoint_of_integrable_nablaRic_bound
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (R : SmoothRiemannianMetric I M) (α : M)
    {a b B C : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) α)
    {U : Set E} (hU : IsOpen U) (hUchart : U ⊆ interior (extChartAt I α).target)
    (hUK : MapsTo (extChartAt I α).symm U K)
    (hmetric : ∀ t ∈ Icc a b, MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 0 C)
    (F : ℝ → ℝ) (hF : IntervalIntegrable F volume a b)
    (hRic : ∀ t ∈ Ioo a b, ∀ x ∈ K,
      Real.sqrt (normSq0S (S.metric t) x 3
        (Bounds.ricCovTower (S.metric t) (S.metric t) 1 x)) ≤ F t)
    (i j k : Fin (Module.finrank ℝ E)) :
    TendstoUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) α i j k)
      (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric a) α i j k) (𝓝[Ioo a b] a) U := by
  classical
  let : NeBot (𝓝[Ioo a b] a) := left_nhdsWithin_Ioo_neBot hab
  have hex := fun p q r => exists_tendstoUniformlyOn_chartChristoffel_left_endpoint
    S hS R α hab hregular hK hchart (hUchart.trans interior_subset) hUK
    (fun t ht => hmetric t (Ioo_subset_Icc_self ht)) F hF hRic p q r
  choose Γ hΓ using hex
  have hgram : ∀ p q, TendstoLocallyUniformlyOn
      (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (S.metric t) α p q)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (S.metric a) α p q) (𝓝[Ioo a b] a) U := by
    intro p q
    exact (tendstoUniformlyOn_chartGramOnE_left_endpoint S hS hcarrier hregular R α
      hK hchart hmetric hShi hUK p q).tendstoLocallyUniformlyOn
  have heq := DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.chartChristoffel_limit_eq
    (fun t => S.metric t) (S.metric a) α hU hUchart Γ hgram
    (fun p q r => (hΓ p q r).tendstoLocallyUniformlyOn)
  exact (hΓ i j k).congr_right fun x hx => heq x hx i j k

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Topology _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

theorem tendsto_chartChristoffel_left_endpoint_of_complete_bounded_curvature
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b C : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioc a b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric a))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (x : M) (i j k : Fin (Module.finrank ℝ E)) :
    Tendsto (fun t => DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) x i j k
      (extChartAt I x x)) (𝓝[Ioo a b] a)
      (𝓝 (DifferentialGeometry.Geometry.Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric a) x i j k (extChartAt I x x))) := by
  classical
  obtain ⟨F, hF, hFbound⟩ := exists_integrable_nablaRic_bound_on_initial_interval
    S hS hcarrier hregular hcomplete hC hcurv
  obtain ⟨K, U, hK, hU, _hxK, hxU, hKchart, hUchart, hUK⟩ :=
    DifferentialGeometry.Topology.exists_compact_extChartAt_neighborhood (I := I) x
  have hreg : Ioo a b ⊆ D.regular := fun t ht => hregular ⟨ht.1, ht.2.le⟩
  let A := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hquad : ∀ t ∈ Icc a b, ∀ y ∈ K, ∀ v : TangentSpace I y,
      |S.ricciAt t y (vec2 v v)| ≤ A * (S.metric t).inner y v v := by
    intro t ht y _ v
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, A] using
      DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound S y v (hcurv t ht y)
  have heq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metric_uniform_equivalent_on_closed_interval_of_solution
    S hS hab hcarrier hreg (left_mem_Icc.mpr hab.le) hA hquad
  let B := Real.exp (2 * A * (b - a))
  have hmetric : ∀ t ∈ Icc a b,
      MetricUniformEquivalentOn K (S.metric a) (S.metric t) B := by
    intro t ht
    apply DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (heq 0 t ht)
    simp only [metricEquivalenceFactor, one_mul, B]
    apply Real.exp_le_exp.mpr
    have hdist : |t - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact sub_le_sub_right ht.2 a
    exact mul_le_mul_of_nonneg_left hdist (mul_nonneg (by norm_num) hA)
  have hShi : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 0
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 4 * C)) := by
    intro n hn q t ht y _
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    apply Real.sqrt_le_sqrt
    have htrace := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le S t 0 y
    simpa [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero] using htrace.trans
      (mul_le_mul_of_nonneg_left (hcurv t ht y) (by positivity))
  have hchart : K ⊆ coordinateFrameSet (I := I) x := by
    simpa only [coordinateFrameSet, coordinateTrivializationAt,
      trivializationAt_baseSet_eq_chartAt_source, extChartAt_source] using hKchart
  exact (tendstoUniformlyOn_chartChristoffel_left_endpoint_of_integrable_nablaRic_bound
    S hS (S.metric a) x hab hcarrier hreg hK hchart hU hUchart hUK hmetric hShi
      F hF (fun t ht y _ => hFbound t ⟨ht.1, ht.2.le⟩ y) i j k).tendsto_at hxU

end DifferentialGeometry.RicciFlow

end

set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open DifferentialGeometry.Geometry.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped Manifold _root_.Topology ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

theorem continuousWithinAt_initial_connection_pairing_of_complete_bounded_curvature
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b C : ℝ} (hab : a < b)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioc a b ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.metric a))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Icc a b, ∀ x : M,
      normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (x : M) (u w v : TangentSpace I x) :
    ContinuousWithinAt
      (fun r => (S.metric a).inner x (CovariantDerivative.difference
        (leviCivitaConnection (I := I) (S.metric r))
        (leviCivitaConnection (I := I) (S.metric a)) x u w) v) (Icc a b) a := by
  have hconn : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric t) x i j k
        (extChartAt I x x)) (𝓝[Ioo a b] a)
        (𝓝 (ChartBridge.Christoffel.chartChristoffel (I := I) (S.metric a) x i j k (extChartAt I x x))) := by
    intro i j k
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using
      tendsto_chartChristoffel_left_endpoint_of_complete_bounded_curvature
        S hS hab hcarrier hregular hcomplete hC hcurv x i j k
  have hlim := tendsto_leviCivita_difference_pairing_zero_of_chartChristoffel
    S.metric (S.metric a) (S.metric a) x hconn u w v
  have hz := connectionDifferenceLowAt_self (I := I) (S.metric a) x
  have hz' := congrArg (fun A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x =>
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval A (vec3 (I := I) w u v)) hz
  rw [connectionDifferenceLowAt_apply] at hz'
  have hzero : (S.metric a).inner x (CovariantDerivative.difference
      (leviCivitaConnection (I := I) (S.metric a))
      (leviCivitaConnection (I := I) (S.metric a)) x u w) v = 0 := by
    simpa [vec3, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval, metricCov, leviCivitaConnection] using hz'
  have hi : ContinuousWithinAt
      (fun r => (S.metric a).inner x (CovariantDerivative.difference
        (leviCivitaConnection (I := I) (S.metric r))
        (leviCivitaConnection (I := I) (S.metric a)) x u w) v) (Ioi a) a :=
    (continuousWithinAt_Ioo_iff_Ioi hab).mp (by
      change Tendsto _ _ _
      dsimp only
      rw [hzero]
      exact hlim)
  exact (continuousWithinAt_Icc_iff_Ici hab).mpr (by
    simpa only [insert_Ioi] using hi.insert)

end DifferentialGeometry.RicciFlow

end
