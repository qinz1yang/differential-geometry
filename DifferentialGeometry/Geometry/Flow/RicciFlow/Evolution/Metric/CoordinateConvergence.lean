module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciPairing
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartFrameBounds

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Coordinates.Frame DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_chartGramMatrix_right_endpoint_bound
    (R : SmoothRiemannianMetric I M) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (B C : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)), IsSolutionOn S D →
      ∀ {a b : ℝ}, a < b → Icc a b ⊆ D.carrier → Ioo a b ⊆ D.regular →
      (∀ t ∈ Icc a b, ∀ x ∈ K, ∀ v : TangentSpace I x,
        (S.metric t).inner x v v ≤ B * R.inner x v v) →
      MovingShiBoundOn K a b (fun _ t => S.metric t) 0 C →
      ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        dist (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric b) α x i j)
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric t) α x i j) ≤ L * (b - t) := by
  obtain ⟨Rf, _, hframe⟩ := DifferentialGeometry.Geometry.Metric.Coordinates.exists_pos_bound_chartBasisVec_on_compact R α hK hchart
  refine ⟨max 0 (2 * C * max 0 B * (Rf * Rf)), le_max_left _ _, ?_⟩
  intro D S hS a b hab hcarrier hregular hmetric hShi t ht x hx i j
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1 le_rfl
  have hderiv (s : ℝ) (hs : s ∈ Icc t b) :
      HasDerivWithinAt (fun r => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (S.metric r) α x i j)
        (-2 * S.ricciAt s x
          (vec2 (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)))
        (Icc t b) s :=
    (metric_inner_hasDerivWithinAt_on_closed_interval S hS hab hcarrier hregular
      (hsub hs) x (chartBasisVecFiber (I := I) α i x)
      (chartBasisVecFiber (I := I) α j x)).mono hsub
  have hbound (s : ℝ) (hs : s ∈ Ico t b) :
      ‖-2 * S.ricciAt s x
        (vec2 (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x))‖ ≤
      max 0 (2 * C * max 0 B * (Rf * Rf)) := by
    have hs' : s ∈ Icc a b := ⟨ht.1.trans hs.1, hs.2.le⟩
    have hRic : Real.sqrt (normSq0S (S.metric s) x 2 (S.ricciAt s x)) ≤ C :=
      hShi 0 le_rfl 0 s hs' x hx
    have h := abs_ricci_pairing_le_of_metric_le (I := I) (M := M)
      (S.metric s) R x
      (chartBasisVecFiber (I := I) α i x) (chartBasisVecFiber (I := I) α j x)
      (le_max_left 0 B)
      (fun v => (hmetric s hs' x hx v).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 B) (metric_inner_self_nonneg R x v)))
      hRic (hframe x hx i) (hframe x hx j)
    have h' : |S.ricciAt s x (vec2 (chartBasisVecFiber (I := I) α i x)
        (chartBasisVecFiber (I := I) α j x))| ≤ C * max 0 B * (Rf * Rf) := by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using h
    have hnorm : ‖-2 * S.ricciAt s x (vec2 (chartBasisVecFiber (I := I) α i x)
        (chartBasisVecFiber (I := I) α j x))‖ ≤
        2 * C * max 0 B * (Rf * Rf) := by
      rw [Real.norm_eq_abs, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
      calc
        2 * |S.ricciAt s x (vec2 (chartBasisVecFiber (I := I) α i x)
            (chartBasisVecFiber (I := I) α j x))| ≤
            2 * (C * max 0 B * (Rf * Rf)) := mul_le_mul_of_nonneg_left h' (by norm_num)
        _ = 2 * C * max 0 B * (Rf * Rf) := by ring
    exact hnorm.trans (le_max_right _ _)
  simpa only [dist_eq_norm] using
    norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b (right_mem_Icc.mpr ht.2)

theorem tendstoUniformlyOn_chartGramOnE_right_endpoint
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    {B C : ℝ}
    (hmetric : ∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : MovingShiBoundOn K a b (fun _ t => S.metric t) 0 C)
    {U : Set E} (hU : MapsTo (extChartAt I α).symm U K)
    (i j : Fin (Module.finrank ℝ E)) :
    TendstoUniformlyOn (fun t => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (S.metric t) α i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (S.metric b) α i j) (𝓝[Ioo a b] b) U := by
  obtain ⟨L, _, hL⟩ := exists_chartGramMatrix_right_endpoint_bound R α hK hchart B C
  have hmod : Tendsto (fun t : ℝ => L * (b - t)) (𝓝[Ioo a b] b) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => L * (b - t)) b := by fun_prop
    simpa only [sub_self, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_mem_nhdsWithin, hmod.eventually_lt_const hε]
    with t ht hsmall y hy
  exact (hL S hS hab hcarrier hregular
    (fun s hs x hx v => ((hmetric s hs).2 x hx v).2) hShi t (Ioo_subset_Icc_self ht)
    ((extChartAt I α).symm y) (hU hy) i j).trans_lt hsmall

end DifferentialGeometry.RicciFlow

end

noncomputable section
namespace DifferentialGeometry.RicciFlow
open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Coordinates.Frame DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem tendstoUniformlyOn_chartGramOnE_left_endpoint
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular)
    (R : SmoothRiemannianMetric I M) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hchart : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    {B C : ℝ}
    (hmetric : ∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R (S.metric t) B)
    (hShi : MovingShiBoundOn K a b (fun _ t => S.metric t) 0 C)
    {U : Set E} (hU : MapsTo (extChartAt I α).symm U K)
    (i j : Fin (Module.finrank ℝ E)) :
    TendstoUniformlyOn (fun t : ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (S.metric t) α i j)
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (S.metric a) α i j) (𝓝[Ioo a b] a) U := by
  obtain ⟨L, _, hL⟩ := exists_chartGramMatrix_right_endpoint_bound R α hK hchart B C
  have hmod : Tendsto (fun t : ℝ => L * (t - a)) (𝓝[Ioo a b] a) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => L * (t - a)) a := by fun_prop
    simpa only [sub_self, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_mem_nhdsWithin, hmod.eventually_lt_const hε]
    with t ht hsmall y hy
  have hcarrier' : Icc a t ⊆ D.carrier := by
    intro s hs
    exact hcarrier ⟨hs.1, hs.2.trans ht.2.le⟩
  have hregular' : Ioo a t ⊆ D.regular := by
    intro s hs
    exact hregular ⟨hs.1, hs.2.trans ht.2⟩
  have hmetric' : ∀ s ∈ Icc a t,
      ∀ x ∈ K, ∀ v : TangentSpace I x,
        (S.metric s).inner x v v ≤ B * R.inner x v v := by
    intro s hs x hx v
    exact ((hmetric s ⟨hs.1, hs.2.trans ht.2.le⟩).2 x hx v).2
  have hShi' : MovingShiBoundOn K a t (fun _ s => S.metric s) 0 C := by
    intro n hn q s hs x hx
    exact hShi n hn q s ⟨hs.1, hs.2.trans ht.2.le⟩ x hx
  have hbound := hL S hS ht.1 hcarrier' hregular' hmetric' hShi' a
    ⟨le_rfl, ht.1.le⟩ ((extChartAt I α).symm y) (hU hy) i j
  simpa only [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE, dist_comm] using hbound.trans_lt hsmall

end DifferentialGeometry.RicciFlow

end
