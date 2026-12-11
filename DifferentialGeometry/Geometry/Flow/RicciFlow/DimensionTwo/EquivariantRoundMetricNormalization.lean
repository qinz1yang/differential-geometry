module

public import DifferentialGeometry.Topology.Continuous.Constancy
public import DifferentialGeometry.Analysis.TimeInterval
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceEntropyFlow
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Calculus.MeanValue
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.DimensionTwo
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

private local instance normalizationMeasurable : MeasurableSpace M := borel M
private local instance normalizationBorel : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [Nonempty M] {T : ℝ} (hT : 0 < T)

include hT in
theorem surfaceFlow_totalScalarCurvature_eq_initial
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hdim : Module.finrank ℝ E = 2) {t : ℝ} (ht : t ∈ Ico 0 T) :
    totalScalarCurvature (S.metric t) = totalScalarCurvature (S.metric 0) := by
  rcases ht.1.eq_or_lt with h0 | hpos
  · rw [← h0]
  have hcont : ContinuousOn (fun s => totalScalarCurvature (S.metric s)) (Icc 0 t) :=
    (surfaceFlow_integrals_continuousOn_compact S hS isCompact_Icc
      (Analysis.TimeInterval.RealTimeInterval.icc_subset_carrier_closedOpen hT ht.2)).2.1
  have hconst : ∀ s ∈ Ioc 0 t,
      totalScalarCurvature (S.metric s) = totalScalarCurvature (S.metric t) := by
    intro s hs
    have h := constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc hs.1.le le_rfl))
      (fun r hr => (totalScalarCurvature_hasDerivAt_zero S hS hdim
        (Analysis.TimeInterval.RealTimeInterval.mem_regular_of_mem_Ico hT hs.1 hr ht.2)).hasDerivWithinAt)
    exact (h t ⟨hs.2, le_rfl⟩).symm
  exact (DifferentialGeometry.Topology.Continuous.eq_of_continuousOn_of_eqOn_Ioc hpos hcont hconst).symm

include hT in
theorem surfaceFlow_area_eq_initial_sub
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hdim : Module.finrank ℝ E = 2) {t : ℝ} (ht : t ∈ Ico 0 T) :
    surfaceArea (S.metric t) =
      surfaceArea (S.metric 0) - totalScalarCurvature (S.metric 0) * t := by
  let C := totalScalarCurvature (S.metric 0)
  let F := fun s : ℝ => surfaceArea (S.metric s) + C * s
  change surfaceArea (S.metric t) = surfaceArea (S.metric 0) - C * t
  rcases ht.1.eq_or_lt with h0 | hpos
  · rw [← h0]
    ring
  have hcont : ContinuousOn F (Icc 0 t) :=
    ((surfaceFlow_integrals_continuousOn_compact S hS isCompact_Icc
      (Analysis.TimeInterval.RealTimeInterval.icc_subset_carrier_closedOpen hT ht.2)).1).add
      (continuous_const.mul continuous_id).continuousOn
  have hconst : ∀ s ∈ Ioc 0 t, F s = F t := by
    intro s hs
    have h := constant_of_has_deriv_right_zero (hcont.mono (Icc_subset_Icc hs.1.le le_rfl))
      (fun r hr => by
        have hr' : r ∈ Ioo 0 T := ⟨hs.1.trans_le hr.1, hr.2.trans ht.2⟩
        have hA := surfaceArea_hasDerivAt S hS (Analysis.TimeInterval.RealTimeInterval.mem_regular_of_mem_Ico hT hs.1 hr ht.2)
        have hC := surfaceFlow_totalScalarCurvature_eq_initial hT S hS hdim
          ⟨hr'.1.le, hr'.2⟩
        exact ((hA.add (hasDerivAt_const_mul (x := r) C)).congr_deriv
          (by rw [hC]; ring)).hasDerivWithinAt)
    exact (h t ⟨hs.2, le_rfl⟩).symm
  have h0 := DifferentialGeometry.Topology.Continuous.eq_of_continuousOn_of_eqOn_Ioc hpos hcont hconst
  change surfaceArea (S.metric 0) + C * 0 = surfaceArea (S.metric t) + C * t at h0
  linarith

include hT in
theorem surfaceFlow_lt_extinctionTime
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hdim : Module.finrank ℝ E = 2)
    (hscal : ∀ x, 0 < metricScalarAt (S.metric 0) x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    t < surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) := by
  have hC := totalScalarCurvature_pos (S.metric 0) hscal
  have hA := surfaceArea_pos (I := I) (M := M) (S.metric t)
  rw [surfaceFlow_area_eq_initial_sub hT S hS hdim ht] at hA
  rw [lt_div_iff₀ hC]
  linarith

include hT in
theorem surfaceFlow_le_extinctionTime
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hdim : Module.finrank ℝ E = 2)
    (hscal : ∀ x, 0 < metricScalarAt (S.metric 0) x) :
    T ≤ surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) := by
  by_contra hlt
  rw [not_le] at hlt
  have hstar : 0 ≤ surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) :=
    div_nonneg (surfaceArea_pos (I := I) (M := M) _).le
      (totalScalarCurvature_pos (S.metric 0) hscal).le
  exact lt_irrefl _ (surfaceFlow_lt_extinctionTime hT S hS hdim hscal ⟨hstar, hlt⟩)

def normalizedSurfaceMetric (g : SmoothRiemannianMetric I M) {Tstar t : ℝ} (ht : t < Tstar) :
    SmoothRiemannianMetric I M :=
  scaleMetric (1 / (2 * (Tstar - t))) (one_div_pos.mpr (mul_pos two_pos (sub_pos.mpr ht))) g

include hT in
theorem surfaceFlow_normalized_area
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hdim : Module.finrank ℝ E = 2)
    (hscal : ∀ x, 0 < metricScalarAt (S.metric 0) x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    surfaceArea (normalizedSurfaceMetric (S.metric t)
      (surfaceFlow_lt_extinctionTime hT S hS hdim hscal ht)) =
      totalScalarCurvature (S.metric 0) / 2 := by
  have hC := totalScalarCurvature_pos (S.metric 0) hscal
  have hlt := surfaceFlow_lt_extinctionTime hT S hS hdim hscal ht
  unfold normalizedSurfaceMetric
  rw [surfaceArea_scaleMetric _ hdim, surfaceFlow_area_eq_initial_sub hT S hS hdim ht]
  set A₀ := surfaceArea (S.metric 0)
  set C := totalScalarCurvature (S.metric 0)
  have hden : 0 < A₀ / C - t := sub_pos.mpr hlt
  have hA : A₀ - C * t = C * (A₀ / C - t) := by
    field_simp
  rw [hA]
  generalize A₀ / C - t = X at hden ⊢
  field_simp

include hT in
theorem surfaceFlow_normalized_meanScalarCurvature
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hdim : Module.finrank ℝ E = 2)
    (hscal : ∀ x, 0 < metricScalarAt (S.metric 0) x) {t : ℝ} (ht : t ∈ Ico 0 T) :
    meanScalarCurvature (normalizedSurfaceMetric (S.metric t)
      (surfaceFlow_lt_extinctionTime hT S hS hdim hscal ht)) = 2 := by
  have hC := totalScalarCurvature_pos (S.metric 0) hscal
  unfold meanScalarCurvature
  rw [surfaceFlow_normalized_area hT S hS hdim hscal ht]
  unfold normalizedSurfaceMetric
  rw [totalScalarCurvature_scaleMetric _ hdim,
    surfaceFlow_totalScalarCurvature_eq_initial hT S hS hdim ht]
  field_simp

end DifferentialGeometry.Geometry
