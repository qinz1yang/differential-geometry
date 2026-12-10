module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.RicciLowerMetricComparison
public import DifferentialGeometry.Geometry.Measure.MetricComparison
public import DifferentialGeometry.Analysis.Matrix.Continuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

local instance _root_.DifferentialGeometry.RicciFlow.instMeasurableSpaceVolumeComparison : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem _root_.DifferentialGeometry.RicciFlow.volumeMeasure_le_exp_of_ricci_lower
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn S D) {a b k : ℝ} (hab : a ≤ b)
    (hcar : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {A : Set M} (hA : MeasurableSet A)
    (hRic : ∀ t ∈ Icc a b, ∀ x ∈ A, ∀ v : TangentSpace I x,
      -k * (S.metric t).inner x v v ≤ ricciTensor (S.metric t) x v v) :
    riemannianVolumeMeasure I M (S.metric b) A ≤
      ENNReal.ofReal (Real.exp ((Module.finrank ℝ E : ℝ) * k * (b - a))) *
        riemannianVolumeMeasure I M (S.metric a) A := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hinner : ∀ x ∈ A, ∀ v : TangentSpace I x,
      (S.metric b).inner x v v ≤
        Real.exp (2 * k * (b - a)) * (S.metric a).inner x v v :=
    fun x hx v =>
      DifferentialGeometry.RicciFlow.metric_inner_le_exp_mul_of_ricci_lower_bound
        (I := I) (M := M) S hS hab hcar hreg x v
        (fun t ht => by
          simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
            metricRicciAt_apply_eq_ricciTensor] using
            hRic t (Ioo_subset_Icc_self ht) x hx v)
  have hvol := Geometry.Measure.riemannianVolumeMeasure_apply_le_of_inner_le
    (I := I) (M := M) (S.metric a) (S.metric b)
    (Real.exp_pos (2 * k * (b - a))) hA hinner
  have hroot : Real.sqrt ((Real.exp (2 * k * (b - a))) ^ Module.finrank ℝ E) =
      Real.exp ((Module.finrank ℝ E : ℝ) * k * (b - a)) := by
    have hsquare : (Real.exp (2 * k * (b - a))) ^ Module.finrank ℝ E =
        (Real.exp ((Module.finrank ℝ E : ℝ) * k * (b - a))) ^ 2 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [hsquare, Real.sqrt_sq (Real.exp_pos _).le]
  rwa [hroot] at hvol

end DifferentialGeometry.RicciFlow
