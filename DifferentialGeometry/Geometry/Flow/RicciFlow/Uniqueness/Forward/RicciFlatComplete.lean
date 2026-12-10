module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Stationary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BufferedReference

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

theorem metric_eq_of_ricci_flat_of_complete_bounded_curvature
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo a b) (huv : u ≤ v)
    (hreg : Ioo a b ⊆ D.regular)
    (hcomplete : ∀ t ∈ Ioo a b, RiemannianMetricComplete (S.metric t))
    (hbound : ∀ r s, a < r → r < s → s < b →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc r s, ∀ x : M,
        normSq0S (I := I) (S.metric t) x 4
          (metricRm04At (S.metric t) x) ≤ C)
    (hRicci : ∀ (x : M) (w z : TangentSpace I x),
      ricciTensor (S.metric u) x w z = 0) :
    S.metric v = S.metric u := by
  obtain ⟨c, hvc, hcb⟩ := exists_between hv.2
  have huc : u < c := huv.trans_lt hvc
  let U := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (S.metric u)
  have hU : IsSolutionOn U (Analysis.TimeInterval.RealTimeInterval.closedOpen u c huc) :=
    isSolutionOn_const_of_ricciTensor_eq_zero (S.metric u) hRicci _
  obtain ⟨C, hC, hcurv⟩ := hbound u c hu.1 huc hcb
  have hUbound : ∀ t ∈ Ico u c, ∀ x : M,
      normSq0S (U.metric t) x 4 (U.rm04 t x) ≤ C := by
    intro t _ x
    exact hcurv u ⟨le_rfl, huc.le⟩ x
  have heq := forward_unique_on_closedOpen_of_complete_bounded_curvature_of_buffered_reference
    huc U S hU hS hu hcb hreg hcomplete hbound hC hUbound rfl
  exact (heq v ⟨huv, hvc⟩).symm

end DifferentialGeometry.RicciFlow
