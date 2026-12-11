module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlicePinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
public import DifferentialGeometry.Geometry.Curvature.ScalarSectional
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SectionalScalarBounds

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Curvature.DimensionThree
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slice_rm_bound_of_scalar {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : RegularSlice F.observation) (v : Icc (0 : ℝ) s.history.horizon),
      v ≤ sliceTop s → ∀ (x : (s.history.stageAt v).Carrier) (Mb : ℝ), 1 ≤ Mb →
      metricScalarAt (s.history.stageMetric (s.history.activeStage v) v) x ≤ Mb →
      Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) x 4
        (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) x)) ≤ C * Mb := by
  obtain ⟨Phi, hPhi, hpin⟩ := hpinchS Hp
  refine ⟨Real.sqrt 3 * (1 + 4 * Phi 1), ?_, ?_⟩
  · have := hPhi.pos 1
    have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  intro s v hv x Mb hM hR
  have hdim : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) = 3 := finrank_euclideanSpace_fin
  exact sqrt_normSq0S_le_of_admissiblePinching hPhi _ x hdim hM (hpin s v hv x) hR

end DifferentialGeometry.RicciFlow.LongTime
