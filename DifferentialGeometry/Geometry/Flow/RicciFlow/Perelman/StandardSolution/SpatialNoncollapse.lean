module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardScalarLower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Curvature.ScalarControlsRm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ComponentBallTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ConnectedNoncollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LifetimeInterval
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentInjectivity
public import DifferentialGeometry.Geometry.Neck.StandardCap.InjectivityRadius
public import DifferentialGeometry.Topology.Order.Interval

open DifferentialGeometry.RicciFlow.Noncollapsing

@[expose] public section

@[expose] public section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.ScalarHarnack.E3 := EuclideanSpace ℝ (Fin 3)

private theorem PartialStandardSolution.harnack_curvature_bound
    (S : PartialStandardSolution) :
    ∀ a b : ℝ, Icc a b ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular →
      ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.ScalarHarnack.E3,
        normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x) ≤ C := by
  intro a b hab
  by_cases h : a ≤ b
  · have hb := (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos b).mp (hab ⟨h, le_rfl⟩)
    obtain ⟨K, _, hK⟩ := S.curvature_bound b hb.1.le hb.2
    refine ⟨K ^ 2, ?_⟩
    intro t ht x
    exact (Real.sqrt_le_iff.mp (hK t
      ⟨((mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mp (hab ht)).1.le, ht.2⟩ x)).2
  · refine ⟨0, ?_⟩
    intro t ht
    exact (h (ht.1.trans ht.2)).elim

private theorem PartialStandardSolution.scalar_time_mul_le_of_pos
    (S : PartialStandardSolution) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (ht : t ∈ S.domain) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.ScalarHarnack.E3) :
    s * metricScalarAt (S.metric s) x ≤ t * metricScalarAt (S.metric t) x := by
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht
  have hregular : ∀ a : ℝ, 0 < a → a < s →
      Icc a t ⊆ (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
    intro a ha has r hr
    exact (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos r).mpr
      ⟨ha.trans_le hr.1, (ENNReal.ofReal_le_ofReal hr.2).trans_lt htime.2⟩
  have hshift (a : ℝ) (ha : 0 < a) (has : a < s) :
      (s - a) * metricScalarAt (S.metric s) x ≤
        (t - a) * metricScalarAt (S.metric t) x := by
    have hmono := hamilton_scalar_clock_monotoneOn S.toSolutionOn S.isSolutionOn
      (fun r hr => S.complete r ((lifetimeInterval S.lifetime S.lifetime_pos).regular_subset hr))
      S.harnack_curvature_bound
      (fun r hr y => S.curvatureOperator_nonnegative r
        ((lifetimeInterval S.lifetime S.lifetime_pos).regular_subset hr) y)
      has (hregular a ha has) x
    exact hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hleft : Tendsto
      (fun a : ℝ => (s - a) * metricScalarAt (S.metric s) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (s * metricScalarAt (S.metric s) x)) := by
    have hc : Continuous (fun a : ℝ => (s - a) * metricScalarAt (S.metric s) x) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa only [sub_zero] using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  have hright : Tendsto
      (fun a : ℝ => (t - a) * metricScalarAt (S.metric t) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (t * metricScalarAt (S.metric t) x)) := by
    have hc : Continuous (fun a : ℝ => (t - a) * metricScalarAt (S.metric t) x) :=
      (continuous_const.sub continuous_id).mul continuous_const
    simpa only [sub_zero] using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with a ha has
  exact hshift a ha has

theorem PartialStandardSolution.scalar_time_mul_le
    (S : PartialStandardSolution) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ∈ S.domain) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.ScalarHarnack.E3) :
    s * metricScalarAt (S.metric s) x ≤ t * metricScalarAt (S.metric t) x := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [zero_mul]
    exact mul_nonneg hst (metricScalarAt_nonnegative_of_curvatureOperator_nonnegative
      (S.metric t) x (S.curvatureOperator_nonnegative t ht x))
  · exact S.scalar_time_mul_le_of_pos hs hst ht x

theorem PartialStandardSolution.scalar_time_mul_monotoneOn
    (S : PartialStandardSolution) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.ScalarHarnack.E3) :
    MonotoneOn (fun t : ℝ => t * metricScalarAt (S.metric t) x) S.domain := by
  intro s hs t ht hst
  exact S.scalar_time_mul_le
    ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mp hs).1 hst ht x

end DifferentialGeometry.RicciFlow
end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem fixed_terminal_ball_noncollapsed_complete
    (H K c : ℝ) (hH : 0 < H) (hK : 0 < K) (hc : 0 < c)
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D) (hT : 0 < (time : ℝ)) (hTH : (time : ℝ) ≤ H)
    (hnonneg : D.carrier ⊆ Ici (0 : ℝ))
    (hcarrier : Icc (0 : ℝ) (time : ℝ) ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) (time : ℝ) ⊆ D.regular)
    (hcomplete : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.metric t))
    (hbounded : ∃ Q : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ Q)
    (hinit : ∀ z : M,
      Real.sqrt (normSq0S (I := I) (S.metric 0) z 4 (S.rm04 0 z)) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (S.metric 0)
        (hcomplete 0 ⟨le_rfl, hT.le⟩) p)
    (B : FlowMetricBall S time)
    (hballSlab : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier)
    (hRm : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S t z ≤ 1) :
    B.IsKappaNoncollapsed
      (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c) := by
  let C := connectedComponentOpen (I := I) B.center
  let : SigmaCompactSpace C :=
    (isClosed_connectedComponent (x := B.center)).sigmaCompactSpace
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := I) B.center
  let : T2Space (TangentBundle I C) := inferInstance
  let SC : SolutionBasic.SolutionFamily (I := I) (M := C) := solutionOnRestrictOpen (I := I) S C
  let BC : FlowMetricBall SC time := StandardSolution.onConnectedComponent B
  have hSC : IsSolutionOn SC D := isSolutionOn_restrict_connCompOpen S hS B.center
  have hcompleteC : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := I) (SC.metric t) := by
    intro t ht
    exact riemannianMetricComplete_restrictOpen_connCompOpen
      (I := I) (S.metric t) B.center (hcomplete t ht)
  have hnormC (t : ℝ) (x : C) :
      FlowMetricBall.rmNormSq SC t x = FlowMetricBall.rmNormSq S t (x : M) :=
    rmNormSq_restrict_connCompOpen S B.center t x
  have hboundedC : ∃ Q : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : C,
      normSq0S (I := I) (SC.metric t) z 4 (SC.rm04 t z) ≤ Q := by
    obtain ⟨Q, hQ⟩ := hbounded
    refine ⟨Q, ?_⟩
    intro t ht z
    change FlowMetricBall.rmNormSq SC t z ≤ Q
    rw [hnormC]
    exact hQ t ht (z : M)
  have hinitC : ∀ z : C,
      Real.sqrt (normSq0S (I := I) (SC.metric 0) z 4 (SC.rm04 0 z)) ≤ K := by
    intro z
    change Real.sqrt (FlowMetricBall.rmNormSq SC 0 z) ≤ K
    rw [hnormC]
    exact hinit (z : M)
  have hInjC : ∀ p : C, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (SC.metric 0)
        (hcompleteC 0 ⟨le_rfl, hT.le⟩) p := by
    intro p
    exact (hInj (p : M)).trans
      (ConnectedComponentInjectivity.intrinsicInjectivityRadiusOf_le_restrictOpen_connCompOpen (I := I)
        (S.metric 0) (hcomplete 0 ⟨le_rfl, hT.le⟩) B.center p)
  obtain ⟨hballSlabC, hRmC⟩ :=
    StandardSolution.fixed_terminal_rm_control_onConnectedComponent B hballSlab hRm
  have hBC : BC.IsKappaNoncollapsed
      (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c) :=
    fixed_terminal_ball_noncollapsed_connected H K c hH hK hc SC hSC time hT hTH
      hnonneg hcarrier hregular hcompleteC hboundedC hinitC hInjC BC hballSlabC hRmC
  exact (StandardSolution.onConnectedComponent_noncollapsed_iff B
    (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c)).mp hBC

end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

section Predicate

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

def FixedTerminalBallNoncollapsedBelowScale
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) (kappa rho : ℝ) : Prop :=
  0 < rho ∧ ∀ (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D) (B : FlowMetricBall S time),
    B.radius ≤ rho →
    Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier →
    (∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
      Real.sqrt (FlowMetricBall.rmNormSq S t z) ≤ (B.radius ^ 2)⁻¹) →
    B.IsKappaNoncollapsed kappa

end Predicate

private theorem radius_four_mul_le_one_of_sqrt_le
    {r a : ℝ} (hr : 0 < r) (h : Real.sqrt a ≤ (r ^ 2)⁻¹) :
    r ^ 4 * a ≤ 1 := by
  have hsq : a ≤ ((r ^ 2)⁻¹) ^ 2 := (Real.sqrt_le_iff.mp h).2
  calc
    r ^ 4 * a ≤ r ^ 4 * ((r ^ 2)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (pow_nonneg hr.le _)
    _ = 1 := by
      rw [inv_pow, ← div_eq_mul_inv, ← pow_mul]
      norm_num [hr.ne']

section FiniteLifetime

variable {E F M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem complete_bounded_geometry_noncollapsed_belowScale
    (H rho K c : ℝ) (hH : 0 < H) (hrho : 0 < rho) (hK : 0 < K) (hc : 0 < c)
    (T : ℝ) (hT : 0 < T) (hTH : T ≤ H)
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)))
    (hcomplete : ∀ t ∈ Ico (0 : ℝ) T,
      RiemannianMetricComplete (I := I) (S.metric t))
    (hbounded : ∀ b ∈ Ico (0 : ℝ) T, ∃ Q : ℝ,
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z : M,
        Real.sqrt (FlowMetricBall.rmNormSq S t z) ≤ Q)
    (hinit : ∀ z : M, Real.sqrt (FlowMetricBall.rmNormSq S 0 z) ≤ K)
    (hInj : ∀ p : M, ENNReal.ofReal c ≤
      intrinsicInjectivityRadiusOf (I := I) (S.metric 0)
        (hcomplete 0 ⟨le_rfl, hT⟩) p) :
    FixedTerminalBallNoncollapsedBelowScale S (lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT))
      (boundedGeometryNoncollapseCoeff (Module.finrank ℝ E) H K c) rho := by
  let D := lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)
  have hD : D = Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT := lifetimeInterval_ofReal T hT
  refine ⟨hrho, ?_⟩
  intro time B _hrho hballSlab hRm
  have htime : (time : ℝ) ∈ Ico (0 : ℝ) T := by
    have ht : (time : ℝ) ∈ D.carrier := time.property
    rw [hD] at ht
    exact ht
  have hnonneg : D.carrier ⊆ Ici (0 : ℝ) := by
    rw [hD]
    exact fun _ ht ↦ ht.1
  have hleft : 0 ≤ (time : ℝ) - B.radius ^ 2 :=
    hnonneg (hballSlab ⟨le_rfl, sub_le_self _ (sq_nonneg _)⟩)
  have htimePos : 0 < (time : ℝ) := by
    have hr2 : 0 < B.radius ^ 2 := sq_pos_of_pos B.radius_pos
    linarith only [hleft, hr2]
  have hfull : Icc (0 : ℝ) (time : ℝ) ⊆ D.carrier := by
    rw [hD]
    exact fun _ ht ↦ ⟨ht.1, ht.2.trans_lt htime.2⟩
  have hregular : Ioc (0 : ℝ) (time : ℝ) ⊆ D.regular := by
    rw [hD]
    exact fun _ ht ↦ ⟨ht.1, ht.2.trans_lt htime.2⟩
  have hcompleteTest : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := I) (S.metric t) :=
    fun t ht ↦ hcomplete t ⟨ht.1, ht.2.trans_lt htime.2⟩
  obtain ⟨Q, hQ⟩ := hbounded (time : ℝ) htime
  have hboundedSq : ∃ Q' : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : M,
      normSq0S (I := I) (S.metric t) z 4 (S.rm04 t z) ≤ Q' :=
    ⟨Q ^ 2, fun t ht z ↦ (Real.sqrt_le_iff.mp (hQ t ht z)).2⟩
  have hRmSq : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S t z ≤ 1 :=
    fun t ht z hz ↦ radius_four_mul_le_one_of_sqrt_le B.radius_pos (hRm t ht z hz)
  exact fixed_terminal_ball_noncollapsed_complete H K c hH hK hc S hS time htimePos
    (htime.2.le.trans hTH) hnonneg hfull hregular hcompleteTest hboundedSq hinit hInj
    B hballSlab hRmSq

end FiniteLifetime

universe uE uF uM

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem complete_bounded_geometry_no_local_collapsing
    (n : ℕ) (hn : 2 ≤ n) (H rho K c : ℝ)
    (hH : 0 < H) (hrho : 0 < rho) (hK : 0 < K) (hc : 0 < c) :
    ∃ kappa : ℝ, kappa = boundedGeometryNoncollapseCoeff n H K c ∧ 0 < kappa ∧
      AntitoneOn (fun h : ℝ ↦ boundedGeometryNoncollapseCoeff n h K c) (Ioi 0) ∧
      ∀ (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = n),
        letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
        letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
        ∀ (F : Type uF) [TopologicalSpace F] (I : ModelWithCorners ℝ E F) [I.Boundaryless]
          (M : Type uM) [PseudoMetricSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
          [T2Space M] [SigmaCompactSpace M],
          ∀ (T : ℝ) (hT : 0 < T), T ≤ H →
            ∀ (S : SolutionBasic.SolutionFamily (I := I) (M := M)),
              IsSolutionOn S (lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)) →
              ∀ (hcomplete : ∀ t ∈ Ico (0 : ℝ) T,
                RiemannianMetricComplete (I := I) (S.metric t)),
                (∀ b ∈ Ico (0 : ℝ) T, ∃ Q : ℝ,
                  ∀ t ∈ Icc (0 : ℝ) b, ∀ z : M,
                    Real.sqrt (FlowMetricBall.rmNormSq S t z) ≤ Q) →
                (∀ z : M, Real.sqrt (FlowMetricBall.rmNormSq S 0 z) ≤ K) →
                (∀ p : M, ENNReal.ofReal c ≤
                  intrinsicInjectivityRadiusOf (I := I) (S.metric 0)
                    (hcomplete 0 ⟨le_rfl, hT⟩) p) →
                FixedTerminalBallNoncollapsedBelowScale S (lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT)) kappa rho := by
  refine ⟨boundedGeometryNoncollapseCoeff n H K c, rfl,
    boundedGeometryNoncollapseCoeff_pos n H K c hH hK hc,
    boundedGeometryNoncollapseCoeff_antitoneOn n K c hK hc, ?_⟩
  intro E _ _ _ hdim
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro F _ I _ M _ _ _ _ _ T hT hTH S hS hcomplete hbounded hinit hInj
  have h := complete_bounded_geometry_noncollapsed_belowScale H rho K c
    hH hrho hK hc T hT hTH S hS hcomplete hbounded hinit hInj
  simpa only [hdim] using h

end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.RicciFlow

private abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3 := EuclideanSpace ℝ (Fin 3)

def parabolicCapCurvatureBound : ℝ :=
  Classical.choose (DifferentialGeometry.Geometry.Neck.exists_pos_bound_iterCov_metricRm04 0)

def parabolicCapInjectivityBound : ℝ :=
  Classical.choose Geometry.Neck.StandardCap.exists_pos_le_intrinsicInjectivityRadius

def standardParabolicNoncollapseCoeff : ℝ :=
  boundedGeometryNoncollapseCoeff 3 1 parabolicCapCurvatureBound parabolicCapInjectivityBound

theorem standardParabolicNoncollapseCoeff_pos : 0 < standardParabolicNoncollapseCoeff := by
  have hK : 0 < parabolicCapCurvatureBound :=
    (Classical.choose_spec
      (DifferentialGeometry.Geometry.Neck.exists_pos_bound_iterCov_metricRm04 0)).1
  have hc : 0 < parabolicCapInjectivityBound :=
    (Classical.choose_spec
      Geometry.Neck.StandardCap.exists_pos_le_intrinsicInjectivityRadius).1
  exact boundedGeometryNoncollapseCoeff_pos 3 1 _ _ zero_lt_one hK hc

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem standard_uniform_parabolic_noncollapse :
    Nonempty StandardSolution ∧ 0 < standardParabolicNoncollapseCoeff ∧
      ∀ S : PartialStandardSolution,
        ∀ time : Analysis.TimeInterval.RealTimeInterval.FlowTime (lifetimeInterval S.lifetime S.lifetime_pos),
          (time : ℝ) < 1 → ∀ B : FlowMetricBall S.toSolutionOn time,
            B.radius ≤ 1 →
            Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ S.domain →
            (∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
              Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn t z) ≤ (B.radius ^ 2)⁻¹) →
            B.IsKappaNoncollapsed standardParabolicNoncollapseCoeff := by
  let : NeZero (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3) := ⟨by simp⟩
  have hK : 0 < parabolicCapCurvatureBound :=
    (Classical.choose_spec
      (DifferentialGeometry.Geometry.Neck.exists_pos_bound_iterCov_metricRm04 0)).1
  have hc : 0 < parabolicCapInjectivityBound :=
    (Classical.choose_spec
      Geometry.Neck.StandardCap.exists_pos_le_intrinsicInjectivityRadius).1
  refine ⟨standard_solution_nonempty, standardParabolicNoncollapseCoeff_pos, ?_⟩
  intro S time htimeOne B hradius hslab hRm
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos (time : ℝ)).mp
    time.property
  obtain ⟨T, htimeT, hT1, hTpos, hTlife⟩ :
      ∃ T : ℝ, (time : ℝ) < T ∧ T ≤ 1 ∧ 0 < T ∧ ENNReal.ofReal T < S.lifetime := by
    obtain ⟨r, _hr0, htr, hrl⟩ := ENNReal.lt_iff_exists_real_btwn.mp htime.2
    have htr' : (time : ℝ) < r :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg htime.1).mp htr
    refine ⟨min r 1, lt_min htr' htimeOne, min_le_right _ _, ?_, ?_⟩
    · exact lt_of_le_of_lt htime.1 (lt_min htr' htimeOne)
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hrl
  let D := lifetimeInterval (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hTpos)
  let S' := S.toSolutionOn
  have hS' : IsSolutionOn S' D :=
    (isSolutionOn_lifetime_restrict (T := ENNReal.ofReal T) (T' := S.lifetime)
      (ENNReal.ofReal_pos.mpr hTpos) S.lifetime_pos hTlife.le
      S.toSolutionOn S.isSolutionOn).1
  have hcompleteT : ∀ t ∈ Ico (0 : ℝ) T,
      RiemannianMetricComplete (S'.metric t) := by
    intro t ht
    have htlife : ENNReal.ofReal t < S.lifetime :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).mpr ht.2).trans hTlife
    exact S.complete t
      ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mpr ⟨ht.1, htlife⟩)
  have hboundedT : ∀ b ∈ Ico (0 : ℝ) T, ∃ Q : ℝ,
      ∀ t ∈ Icc (0 : ℝ) b, ∀ z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3,
        Real.sqrt (FlowMetricBall.rmNormSq S' t z) ≤ Q := by
    obtain ⟨Q, _hQ, hbound⟩ := S.curvature_bound T hTpos.le hTlife
    intro b hb
    exact ⟨Q, fun t ht z => hbound t ⟨ht.1, ht.2.trans hb.2.le⟩ z⟩
  have hinitT : ∀ z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3,
      Real.sqrt (FlowMetricBall.rmNormSq S' 0 z) ≤ parabolicCapCurvatureBound := by
    intro z
    change Real.sqrt (normSq0S (S.metric 0) z 4 (metricRm04 (S.metric 0) z)) ≤ _
    rw [S.initial]
    exact (Classical.choose_spec
      (DifferentialGeometry.Geometry.Neck.exists_pos_bound_iterCov_metricRm04 0)).2 z
  have hInjT : ∀ p : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3, ENNReal.ofReal parabolicCapInjectivityBound ≤
      intrinsicInjectivityRadiusOf (S'.metric 0)
        (hcompleteT 0 ⟨le_rfl, hTpos⟩) p := by
    intro p
    simpa only [S', D, parabolicCapInjectivityBound,
      intrinsicInjectivityRadiusOf_model_eq,
      PartialStandardSolution.toSolutionOn_metric, S.initial] using
        (Classical.choose_spec
          Geometry.Neck.StandardCap.exists_pos_le_intrinsicInjectivityRadius).2 p
  have hfixed := complete_bounded_geometry_noncollapsed_belowScale
    (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3) (F := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3) 1 1 parabolicCapCurvatureBound
    parabolicCapInjectivityBound zero_lt_one zero_lt_one hK hc T hTpos hT1
    S' hS' hcompleteT hboundedT hinitT hInjT
  let timeD : Analysis.TimeInterval.RealTimeInterval.FlowTime D :=
    ⟨(time : ℝ), (mem_lifetimeInterval_carrier (ENNReal.ofReal T)
      (ENNReal.ofReal_pos.mpr hTpos) (time : ℝ)).mpr
        ⟨htime.1, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg htime.1).mpr htimeT⟩⟩
  let B' : FlowMetricBall S' timeD := ⟨B.center, B.radius, B.radius_pos⟩
  have hslabD : Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.carrier := by
    intro t ht
    have htS : t ∈ S.domain := hslab ht
    have ht0 : 0 ≤ t :=
      ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp htS).1
    have htT : t < T := lt_of_le_of_lt ht.2 htimeT
    exact (mem_lifetimeInterval_carrier (ENNReal.ofReal T)
      (ENNReal.ofReal_pos.mpr hTpos) t).mpr
        ⟨ht0, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mpr htT⟩
  have hRmD : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B'.set,
      Real.sqrt (FlowMetricBall.rmNormSq S' t z) ≤ (B.radius ^ 2)⁻¹ := by
    intro t ht z hz
    exact hRm t ht z hz
  have hball := hfixed.2 timeD B' hradius hslabD hRmD
  change B.IsKappaNoncollapsed
    (boundedGeometryNoncollapseCoeff (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardParabolicNoncollapse.E3) 1
      parabolicCapCurvatureBound parabolicCapInjectivityBound) at hball
  simpa only [standardParabolicNoncollapseCoeff, finrank_euclideanSpace, Fintype.card_fin]
    using hball


end DifferentialGeometry.RicciFlow

end
end

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardScalarControl.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.normSq_rm_le_scalar_sq
    (S : PartialStandardSolution) (t : ℝ) (ht : t ∈ S.domain) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.StandardScalarControl.E3) :
    normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x) ≤
      100 ^ 2 * (metricScalarAt (S.metric t) x) ^ 2 := by
  exact DifferentialGeometry.Geometry.Curvature.normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
    (S.metric t) x (by simp) (S.curvatureOperator_nonnegative t ht x)

end DifferentialGeometry.RicciFlow

end
end

noncomputable section
open Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3 := EuclideanSpace ℝ (Fin 3)

private theorem PartialStandardSolution.sqrt_rm_le_scalar
    (S : PartialStandardSolution) (t : ℝ) (ht : t ∈ S.domain) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3) :
    Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤
      100 * metricScalarAt (S.metric t) x := by
  have hR := S.one_le_scalar t ht x
  apply (Real.sqrt_le_iff).2
  refine ⟨by linarith, ?_⟩
  simpa only [mul_pow] using S.normSq_rm_le_scalar_sq t ht x

private theorem PartialStandardSolution.sqrt_rm_le_sqrt_rm_of_half_time_le_pos
    (S : PartialStandardSolution) {s t : ℝ}
    (htpos : 0 < t) (ht : t ∈ S.domain) (hst : s ≤ t) (hs : t / 2 ≤ s) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3) :
    Real.sqrt (normSq0S (S.metric s) x 4 (metricRm04 (S.metric s) x)) ≤
      1800 * Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) := by
  have hspos : 0 < s := (half_pos htpos).trans_le hs
  have hstime : s ∈ S.domain := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mpr
    ⟨hspos.le, (ENNReal.ofReal_le_ofReal hst).trans_lt
      ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht).2⟩
  have harnack := S.scalar_time_mul_le hspos.le hst ht x
  have hRs := S.one_le_scalar s hstime x
  have hRt := S.one_le_scalar t ht x
  have hscalar : metricScalarAt (S.metric s) x ≤ 2 * metricScalarAt (S.metric t) x := by
    have hmul := mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ metricScalarAt (S.metric s) x)
    nlinarith
  have hnorm := scalar_abs_le_rm (S.metric t) x
  have hd : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := by
    change Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3 = 3
    exact finrank_euclideanSpace_fin
  norm_num only [hd] at hnorm
  change |metricScalarAt (S.metric t) x| ≤ 9 * Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) at hnorm
  have hcurv := S.sqrt_rm_le_scalar s hstime x
  nlinarith [le_abs_self (metricScalarAt (S.metric t) x)]

theorem PartialStandardSolution.sqrt_rm_le_sqrt_rm_of_half_time_le
    (S : PartialStandardSolution) {s t : ℝ}
    (ht : t ∈ S.domain) (hst : s ≤ t) (hs : t / 2 ≤ s) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3) :
    Real.sqrt (normSq0S (S.metric s) x 4 (metricRm04 (S.metric s) x)) ≤
      1800 * Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) := by
  have ht0 := ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht).1
  rcases ht0.eq_or_lt with rfl | htp
  · have hs0 : s = 0 := by linarith
    rw [hs0]
    nlinarith [Real.sqrt_nonneg (normSq0S (S.metric 0) x 4 (metricRm04 (S.metric 0) x))]
  · exact S.sqrt_rm_le_sqrt_rm_of_half_time_le_pos htp ht hst hs x

private theorem shrink_volume_noncollapsed
    (S : PartialStandardSolution)
    (time : (lifetimeInterval S.lifetime S.lifetime_pos).FlowTime)
    (B : FlowMetricBall S.toSolutionOn time) {q κ : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hB : (B.shrink q hq).IsKappaNoncollapsed κ) :
    B.IsKappaNoncollapsed (κ * q ^ 3) := by
  refine ⟨mul_pos hB.1 (pow_pos hq _), ?_⟩
  have hvol := FlowMetricBall.volume_mono (FlowMetricBall.shrink_nested B hq hq1)
  have hn : Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3 = 3 := finrank_euclideanSpace_fin
  change ENNReal.ofReal (κ * q ^ 3) * ENNReal.ofReal B.radius ^ Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3 ≤ _
  rw [hn]
  have hsmall := hB.2
  change ENNReal.ofReal κ * ENNReal.ofReal (q * B.radius) ^ Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.SpatialNoncollapse.E3 ≤ _ at hsmall
  rw [hn, ENNReal.ofReal_mul hq.le, mul_pow] at hsmall
  rw [ENNReal.ofReal_mul hB.1.le, ENNReal.ofReal_pow hq.le, mul_assoc]
  exact hsmall.trans hvol

theorem PartialStandardSolution.spatially_noncollapsed_of_radius_sq_le_half_time
    (S : PartialStandardSolution)
    (time : (lifetimeInterval S.lifetime S.lifetime_pos).FlowTime)
    (htone : (time : ℝ) < 1)
    (B : FlowMetricBall S.toSolutionOn time)
    (hdepth : (B.radius / 100) ^ 2 ≤ (time : ℝ) / 2) :
    B.IsSpatiallyKappaNoncollapsed (standardParabolicNoncollapseCoeff / 1000000) := by
  intro hspatial
  have htpos : 0 < (time : ℝ) := by
    have hp : 0 < (B.radius / 100) ^ 2 := sq_pos_of_pos (div_pos B.radius_pos (by norm_num))
    linarith
  let small := B.shrink (1 / 100 : ℝ) (by norm_num)
  have hsmallRadius : small.radius = B.radius / 100 := by
    dsimp only [small, FlowMetricBall.shrink]
    ring
  have hsmall_le : small.radius ≤ 1 := by
    rw [hsmallRadius]
    nlinarith [sq_nonneg (B.radius / 100 - 1)]
  have hdom : Icc ((time : ℝ) - small.radius ^ 2) (time : ℝ) ⊆ S.domain := by
    intro s hs
    exact (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos s).mpr
      ⟨by rw [hsmallRadius] at hs; linarith [hs.1],
        (ENNReal.ofReal_le_ofReal hs.2).trans_lt
          ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos (time : ℝ)).mp time.property).2⟩
  have hRm : ∀ s ∈ Icc ((time : ℝ) - small.radius ^ 2) (time : ℝ), ∀ x ∈ small.set,
      Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn s x) ≤ (small.radius ^ 2)⁻¹ := by
    intro s hs x hx
    have hxB : x ∈ B.set := FlowMetricBall.shrink_nested B (by norm_num : (0 : ℝ) < 1 / 100)
      (by norm_num : (1 / 100 : ℝ) ≤ 1) hx
    have hterm := hspatial x hxB
    have htermSqrt : Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn (time : ℝ) x) ≤
        (B.radius ^ 2)⁻¹ := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      have hbr : 0 < B.radius ^ 4 := pow_pos B.radius_pos _
      have hh : FlowMetricBall.rmNormSq S.toSolutionOn (time : ℝ) x ≤ 1 / B.radius ^ 4 :=
        (le_div_iff₀ hbr).mpr (by simpa only [mul_comm] using hterm)
      simpa only [one_div, ← pow_mul, inv_pow] using hh
    have hhalf : (time : ℝ) / 2 ≤ s := by rw [hsmallRadius] at hs; linarith [hs.1]
    have hback := S.sqrt_rm_le_sqrt_rm_of_half_time_le time.property hs.2 hhalf x
    change Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn s x) ≤
      1800 * Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn (time : ℝ) x) at hback
    calc
      _ ≤ 1800 * (B.radius ^ 2)⁻¹ := hback.trans (mul_le_mul_of_nonneg_left htermSqrt (by norm_num))
      _ ≤ (small.radius ^ 2)⁻¹ := by
        rw [hsmallRadius, div_pow, inv_div]
        norm_num
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (sq_nonneg B.radius))
  have hsmall := standard_uniform_parabolic_noncollapse.2.2 S time htone small hsmall_le hdom hRm
  have hfull := shrink_volume_noncollapsed S time B (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num : (1 / 100 : ℝ) ≤ 1) hsmall
  convert hfull using 1
  norm_num
  ring

theorem PartialStandardSolution.spatially_noncollapsed_of_time_ge
    (S : PartialStandardSolution) {δ : ℝ}
    (time : (lifetimeInterval S.lifetime S.lifetime_pos).FlowTime)
    (hδt : δ ≤ (time : ℝ)) (htone : (time : ℝ) < 1)
    (B : FlowMetricBall S.toSolutionOn time)
    (hr : B.radius ≤ Real.sqrt (5000 * δ)) :
    B.IsSpatiallyKappaNoncollapsed (standardParabolicNoncollapseCoeff / 1000000) := by
  have hδ : 0 < δ := by
    have hp := Real.sqrt_pos.mp (B.radius_pos.trans_le hr)
    linarith
  have hsq : B.radius ^ 2 ≤ 5000 * δ := by
    have h := sq_le_sq₀ B.radius_pos.le (Real.sqrt_nonneg (5000 * δ)) |>.2 hr
    rwa [Real.sq_sqrt (by positivity)] at h
  apply S.spatially_noncollapsed_of_radius_sq_le_half_time time
    htone B
  rw [div_pow]
  norm_num
  nlinarith

end DifferentialGeometry.RicciFlow
