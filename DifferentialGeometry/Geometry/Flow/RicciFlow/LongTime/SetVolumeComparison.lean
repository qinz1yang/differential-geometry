module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.VolumeComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
  DifferentialGeometry.RicciFlow
  DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem inner_le_exp_of_ricci_lower
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {a b k : ℝ} (hab : a ≤ b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) (x : M) (v : TangentSpace ThreeModel x)
    (hRic : ∀ t ∈ Icc a b,
      -k * (S.metric t).inner x v v ≤ ricciTensor (S.metric t) x v v) :
    (S.metric b).inner x v v ≤
      Real.exp (2 * k * (b - a)) * (S.metric a).inner x v v := by
  let _ : CompleteSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := FiniteDimensional.completeSpace ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
  exact DifferentialGeometry.RicciFlow.metric_inner_le_exp_mul_of_ricci_lower_bound
    (I := ThreeModel) (M := M) S hS hab hcar hreg x v
    (fun t ht => by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
        metricRicciAt_apply_eq_ricciTensor] using
        hRic t (Ioo_subset_Icc_self ht))

local instance instMeasurableSpaceSetVolumeComparison : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem setVolume_le_exp_of_ricci_lower [SigmaCompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {a b k : ℝ} (hab : a ≤ b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) {A : Set M} (hA : MeasurableSet A)
    (hRic : ∀ t ∈ Icc a b, ∀ x ∈ A, ∀ v : TangentSpace ThreeModel x,
      -k * (S.metric t).inner x v v ≤ ricciTensor (S.metric t) x v v) :
    riemannianVolumeMeasure ThreeModel M (S.metric b) A ≤
      ENNReal.ofReal (Real.exp (3 * k * (b - a))) *
        riemannianVolumeMeasure ThreeModel M (S.metric a) A := by
  have hfin : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  convert DifferentialGeometry.RicciFlow.volumeMeasure_le_exp_of_ricci_lower
    (I := ThreeModel) (M := M) S hS hab hcar hreg hA hRic using 2
  norm_num [hfin]

theorem setVolume_ge_exp_of_ricci_lower [SigmaCompactSpace M]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := M)) (hS : IsSolutionOn S D)
    {a b k : ℝ} (hab : a ≤ b) (hcar : Icc a b ⊆ D.carrier)
    (hreg : Ioo a b ⊆ D.regular) {A : Set M} (hA : MeasurableSet A)
    (hRic : ∀ t ∈ Icc a b, ∀ x ∈ A, ∀ v : TangentSpace ThreeModel x,
      -k * (S.metric t).inner x v v ≤ ricciTensor (S.metric t) x v v) :
    ENNReal.ofReal (Real.exp (-(3 * k * (b - a)))) *
        riemannianVolumeMeasure ThreeModel M (S.metric b) A ≤
      riemannianVolumeMeasure ThreeModel M (S.metric a) A := by
  have hh := mul_le_mul'
    (le_refl (ENNReal.ofReal (Real.exp (-(3 * k * (b - a))))))
    (setVolume_le_exp_of_ricci_lower S hS hab hcar hreg hA hRic)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hh

end DifferentialGeometry.RicciFlow.LongTime
