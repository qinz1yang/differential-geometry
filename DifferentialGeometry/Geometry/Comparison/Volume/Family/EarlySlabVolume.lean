module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Comparison.Volume.CompactFamily
public import DifferentialGeometry.Geometry.Comparison.Volume.Family.ParameterControl
public import DifferentialGeometry.Geometry.Metric.Distance.Basic

@[expose] public section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Volume.Family

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open _root_.Bundle MeasureTheory _root_.Metric Set

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [T3Space M] [ConnectedSpace M] [CompactSpace M]
variable [I.Boundaryless] [BoundarylessManifold I M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [BoundarylessManifold I M] in
theorem family_early_slab_volume
    [T2Space (TangentBundle I M)]
    {omega : Real} (h0omega : 0 < omega)
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M)
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega) g_fam)
    {rho : Real} (hrho : 0 < rho) :
    ∃ tau kappa : Real, 0 < tau ∧ tau < omega ∧ 0 < kappa ∧
      ∀ (t : Analysis.TimeInterval.RealTimeInterval.FlowTime (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega)),
        (t : Real) ≤ tau →
        ∀ (p : M) {r : Real}, 0 < r → r ≤ rho →
          ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank Real E ≤
            riemannianVolumeMeasure (I := I) (M := M) (g_fam (t : Real))
              {x : M | riemannianEDistOf (I := I) (g_fam (t : Real)) p x <
                ENNReal.ofReal r} := by
  let tau : Real := omega / 2
  have htau : 0 < tau := by
    dsimp only [tau]
    linarith
  have htau_lt : tau < omega := by
    dsimp only [tau]
    linarith
  have hKc : IsCompact (Set.Icc (0 : Real) tau) := isCompact_Icc
  have hK : Set.Icc (0 : Real) tau ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 omega h0omega).carrier := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt htau_lt⟩
  obtain ⟨kappa, hkappa, hsmall⟩ :=
    exists_uniform_small_ball_volume_lower_bound_of_compact_family
      (I := I) (M := M) g_fam hG hKc hK hrho
  refine ⟨tau, kappa, htau, htau_lt, hkappa, ?_⟩
  intro t ht p r hr hrrho
  exact hsmall (t : Real) ⟨t.2.1, ht⟩ p r hr hrrho

end DifferentialGeometry.Geometry.Comparison.Volume.Family

end
