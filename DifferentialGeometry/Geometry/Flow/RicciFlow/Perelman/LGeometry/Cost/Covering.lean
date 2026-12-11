module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.LocalPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.UpperSemicontinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.DynamicProgramming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureBounds

public section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N] [PreconnectedSpace N] {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_lCost_basepoint_add_bound_of_compact
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hregular : Iic T ⊆ D.regular)
    (hscalar : ∀ t ≤ T, ∀ y : M, 0 ≤ S.scalar t y) (p : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p' q : M, ∀ tau : ℝ, 1 < tau →
      lCost S T p q tau ≤ lCost S T p' q tau + C := by
  let : SigmaCompactSpace M := inferInstance
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hreg (tau : ℝ) : Icc (T - tau) T ⊆ D.regular := fun _ ht => hregular ht.2
  obtain ⟨K0, _, hK0⟩ := exists_curvature_bound_on_closed_interval_of_isSolutionOn S hS (hreg 1)
  have husc := upperSemicontinuous_lCost_of_complete_bounded_curvature S hS K0 T
    (RiemannianMetricComplete.of_compact (S.metric T)) p 1 zero_lt_one (hreg 1) hK0
  obtain ⟨C, hC⟩ := (husc.upperSemicontinuousOn univ).bddAbove_of_isCompact (isCompact_univ : IsCompact (univ : Set M))
  have hbound (y : M) : lCost S T p y 1 ≤ max C 0 :=
    (hC (mem_image_of_mem (fun y => lCost S T p y 1) (mem_univ y))).trans (le_max_left _ _)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro p' q tau htau
  have htau0 : 0 < tau := zero_lt_one.trans htau
  have hroot : 1 < Real.sqrt tau := (Real.lt_sqrt zero_le_one).mpr (by simpa using htau)
  have hroot2 : (Real.sqrt tau) ^ 2 = tau := Real.sq_sqrt htau0.le
  obtain ⟨K, _, hK⟩ := exists_curvature_bound_on_closed_interval_of_isSolutionOn S hS (hreg tau)
  by_contra hnot
  have hcost : lCost S T p' q tau < lCost S T p q tau - max C 0 := by linarith
  obtain ⟨alpha, halpha, ha0, haend, hact⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected S T p' q tau htau0 _ hcost
  have htime (a b : ℝ) : ∀ s ∈ Icc a b, T - s ^ 2 ∈ D.carrier :=
    fun s _ => D.regular_subset (hregular (sub_le_self T (sq_nonneg s)))
  have hint01 := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T 0 1 zero_le_one alpha halpha.contMDiffOn (htime 0 1)
  have hint1r := intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier
    S hS.smoothMetric ⟨hS.scalarCont⟩ T 1 (Real.sqrt tau) hroot.le alpha halpha.contMDiffOn (htime 1 _)
  have hnonneg : 0 ≤ lRegularizedAction S T alpha 0 1 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro s _
    exact add_nonneg (mul_nonneg (by norm_num) (metric_inner_self_nonneg _ _ _))
      (mul_nonneg (by positivity) (hscalar _ (sub_le_self T (sq_nonneg s)) _))
  have hsum := lRegularizedAction_add S T alpha 0 1 (Real.sqrt tau) hint01 hint1r
  have hjoin := lCost_le_add_lRegularizedAction_of_curvature_bound_on_carrier
    S hS K T zero_lt_one hroot
    (by simpa only [hroot2] using (hreg tau).trans D.regular_subset)
    (by simpa only [hroot2, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using hK) p alpha halpha
  rw [hroot2, haend, one_pow] at hjoin
  have hb := hbound (alpha 1)
  linarith

theorem exists_lCost_covering_sub_le_of_compact
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := N)) (hS : IsSolutionOn S D)
    (p : M → N) (hp : IsLocalDiffeomorph I I ∞ p) (hcover : IsCoveringMap p)
    (T : ℝ) (hregular : Iic T ⊆ D.regular)
    (hscalar : ∀ t ≤ T, ∀ y : N, 0 ≤ S.scalar t y) (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : M, ∀ tau : ℝ, 1 < tau →
      0 ≤ lCost (S.localPullback p hp) T x y tau - lCost S T (p x) (p y) tau ∧
      lCost (S.localPullback p hp) T x y tau - lCost S T (p x) (p y) tau ≤ C := by
  let U := S.localPullback p hp
  have hU : IsSolutionOn U D := hS.localPullback p hp
  have hscalarU : ∀ t ≤ T, ∀ y : M, 0 ≤ U.scalar t y := by
    intro t ht y
    rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_scalar]
    exact hscalar t ht (p y)
  obtain ⟨C, hC, hbound⟩ := exists_lCost_basepoint_add_bound_of_compact U hU T hregular hscalarU x
  refine ⟨C, hC, ?_⟩
  intro y tau htau
  have htau0 : 0 < tau := zero_lt_one.trans htau
  constructor
  · by_contra hnot
    have hlt : lCost U T x y tau < lCost S T (p x) (p y) tau := by linarith
    obtain ⟨beta, hbeta, hb0, hbtau, hact⟩ :=
      exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected U T x y tau htau0 _ hlt
    have hpBeta : ContMDiff 𝓘(ℝ, ℝ) I 1 (p ∘ beta) :=
      (hp.contMDiff.of_le (by simp)).comp hbeta
    have hbase := lCost_le_lRegularizedAction_of_scalar_nonneg S (T := T) htau0.le
      (fun s hs z => hscalar _ (sub_le_self T hs.1) z) (p ∘ beta) hpBeta
    change lCost S T (p (beta 0)) (p (beta (Real.sqrt tau))) tau ≤ _ at hbase
    rw [hb0, hbtau, ← lRegularizedAction_localPullback S p hp T hbeta] at hbase
    exact (not_lt_of_ge hbase) hact
  · by_contra hnot
    have hlt : lCost S T (p x) (p y) tau < lCost U T x y tau - C := by linarith
    obtain ⟨alpha, halpha, ha0, hata, hact⟩ :=
      exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected S T (p x) (p y) tau htau0 _ hlt
    obtain ⟨beta, hbetaEnd, hproject, hbeta, haction, _⟩ :=
      exists_contMDiff_curve_lift_preserving_action S p hp hcover alpha halpha
        (Real.sqrt tau) y hata.symm
    have hupper := lCost_le_lRegularizedAction_of_scalar_nonneg U (T := T) htau0.le
      (fun s hs z => hscalarU _ (sub_le_self T hs.1) z) beta hbeta
    rw [hbetaEnd, haction T 0 (Real.sqrt tau)] at hupper
    have hcompare := hbound (beta 0) y tau htau
    linarith

end DifferentialGeometry.RicciFlow.Perelman
