module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciQuadraticForm
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

public section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem abs_metric_inner_derivWithin_le_riemannNorm
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b t : ℝ} (hab : a < b) (hcarrier : Icc a b ⊆ D.carrier)
    (hregular : Ioo a b ⊆ D.regular) (ht : t ∈ Icc a b)
    (x : M) (v : TangentSpace I x) :
    |derivWithin (fun u => (S.metric u).inner x v v) (Icc a b) t| ≤
      2 * (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) *
          (S.metric t).inner x v v := by
  have hd := (metric_inner_hasDerivWithinAt_on_closed_interval S hS hab hcarrier hregular ht x v v).derivWithin
    (uniqueDiffOn_Icc hab t ht)
  have hric := abs_ricciTensor_le_finrank_sq_mul_sqrt_normSq
    (I := I) (M := M) (g := S.metric t) (x := x) v v
  have hvv : 0 ≤ (S.metric t).inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg (S.metric t) x v
  have hric' : |S.ricciAt t x (vec2 v v)| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) *
          (S.metric t).inner x v v := by
    change |metricRicciAt (I := I) (M := M) (S.metric t) x
      (vec2 (I := I) v v)| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (I := I) (S.metric t) x 4
          (metricRm04At (I := I) (S.metric t) x)) *
          (S.metric t).inner x v v
    calc
      |metricRicciAt (I := I) (M := M) (S.metric t) x
          (vec2 (I := I) v v)| ≤
          (Module.finrank ℝ E : ℝ) ^ 2 *
            Real.sqrt (normSq0S (I := I) (S.metric t) x 4
              (metricRm04At (I := I) (S.metric t) x)) *
              Real.sqrt ((S.metric t).inner x v v) *
                Real.sqrt ((S.metric t).inner x v v) := hric
      _ = (Module.finrank ℝ E : ℝ) ^ 2 *
            Real.sqrt (normSq0S (I := I) (S.metric t) x 4
              (metricRm04At (I := I) (S.metric t) x)) *
              (Real.sqrt ((S.metric t).inner x v v) *
                Real.sqrt ((S.metric t).inner x v v)) := by ring
      _ = (Module.finrank ℝ E : ℝ) ^ 2 *
            Real.sqrt (normSq0S (I := I) (S.metric t) x 4
              (metricRm04At (I := I) (S.metric t) x)) *
              (S.metric t).inner x v v := by
        rw [Real.mul_self_sqrt hvv]
  change |S.ricciAt t x (vec2 v v)| ≤
    (Module.finrank ℝ E : ℝ) ^ 2 *
      Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) *
        (S.metric t).inner x v v at hric'
  rw [hd, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  calc
    _ ≤ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) *
          (S.metric t).inner x v v) :=
      mul_le_mul_of_nonneg_left hric' (by norm_num)
    _ = _ := by ring

end DifferentialGeometry.RicciFlow
