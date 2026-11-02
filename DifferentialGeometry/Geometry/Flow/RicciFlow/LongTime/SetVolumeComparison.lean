import Mathlib
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Geometry.Measure.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.VolumeComparison

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
  DifferentialGeometry.RicciFlow
  DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem inner_le_exp_of_ricci_lower
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    {a b k : ℝ} (hab : a ≤ b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (x : M) (v : TangentSpace ThreeModel x)
    (hRic : ∀ t ∈ Icc a b,
      -k * (S.base.metric t).inner x v v ≤ ricciTensor (S.base.metric t) x v v) :
    (S.base.metric b).inner x v v ≤
      Real.exp (2 * k * (b - a)) * (S.base.metric a).inner x v v := by
  let _ : CompleteSpace ThreeSpace := FiniteDimensional.complete ℝ ThreeSpace
  exact DifferentialGeometry.RicciFlow.metric_inner_le_exp_mul_of_ricci_lower_bound
    (I := ThreeModel) (M := M) S hS hab hcar hreg x v
    (fun t ht => by
      simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
        metricRicciAt_apply_eq_ricciTensor] using
        hRic t (Ioo_subset_Icc_self ht))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem setVolume_le_exp_of_ricci_lower [SigmaCompactSpace M]
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    {a b k : ℝ} (hab : a ≤ b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) {A : Set M} (hA : MeasurableSet A)
    (hRic : ∀ t ∈ Icc a b, ∀ x ∈ A, ∀ v : TangentSpace ThreeModel x,
      -k * (S.base.metric t).inner x v v ≤ ricciTensor (S.base.metric t) x v v) :
    riemannianVolumeMeasure ThreeModel M (S.base.metric b) A ≤
      ENNReal.ofReal (Real.exp (3 * k * (b - a))) *
        riemannianVolumeMeasure ThreeModel M (S.base.metric a) A := by
  have hfin : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  convert DifferentialGeometry.PDE.RicciFlow.volumeMeasure_le_exp_of_ricci_lower
    (I := ThreeModel) (M := M) S hS hab hcar hreg hA hRic using 2
  norm_num [hfin]

theorem setVolume_ge_exp_of_ricci_lower [SigmaCompactSpace M]
    (S : SolutionOn (I := ThreeModel) (M := M) D) (hS : IsSolutionOn S)
    {a b k : ℝ} (hab : a ≤ b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) {A : Set M} (hA : MeasurableSet A)
    (hRic : ∀ t ∈ Icc a b, ∀ x ∈ A, ∀ v : TangentSpace ThreeModel x,
      -k * (S.base.metric t).inner x v v ≤ ricciTensor (S.base.metric t) x v v) :
    ENNReal.ofReal (Real.exp (-(3 * k * (b - a)))) *
        riemannianVolumeMeasure ThreeModel M (S.base.metric b) A ≤
      riemannianVolumeMeasure ThreeModel M (S.base.metric a) A := by
  have hh := mul_le_mul'
    (le_refl (ENNReal.ofReal (Real.exp (-(3 * k * (b - a))))))
    (setVolume_le_exp_of_ricci_lower S hS hab hcar hreg hA hRic)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hh

end DifferentialGeometry.RicciFlow.LongTime
