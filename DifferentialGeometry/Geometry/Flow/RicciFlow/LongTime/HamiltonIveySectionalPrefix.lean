import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HamiltonIveySmallScaleBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem fixedHamiltonIvey_prefix
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon) (hvs : (v : ℝ) ≤ s.time) :
    ∀ x, InFixedHamiltonIveyRegion
      ((sliceTowerHistory s).stageMetric ((sliceTowerHistory s).activeStage v) v)
      (Hp.pinchingShift + v) x := by
  obtain ⟨v1, h0, h1⟩ := v
  set N := sliceTowerHistory s
  set cut := sliceTowerTime s
  let v' : Icc (0 : ℝ) s.history.horizon := ⟨v1, h0, hvs⟩
  have hst : s.history.stage (s.history.activeStage v') =
      N.stage (N.activeStage (restrictTime N cut v')) := N.restrict_stageAt cut v'
  have hm : HEq (s.history.stageMetric (s.history.activeStage v') v')
      (N.stageMetric (N.activeStage (restrictTime N cut v')) (restrictTime N cut v')) :=
    N.restrict_sliceMetric cut v'
  exact stageMetric_transport hst hm
    (fun Q m => ∀ x : Q.Carrier, InFixedHamiltonIveyRegion m (Hp.pinchingShift + v1) x)
    (slice_history_mem_fixedHamiltonIveyRegion Hp s v')

theorem sectional_of_scalar_prefix
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ b : ℝ, 0 < b ∧ ∀ (s : RegularSlice F.observation)
      (v : Icc (0 : ℝ) (sliceTowerHistory s).horizon), (v : ℝ) ≤ s.time →
      ∀ (x : ((sliceTowerHistory s).stageAt v).Carrier) (r : ℝ),
      0 < r → r ≤ b * Real.sqrt v →
      metricScalarAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x ≤ K / r ^ 2 →
      SectionalBoundedBelowAt ((sliceTowerHistory s).stageMetric
        ((sliceTowerHistory s).activeStage v) v) x (-(r ^ 2)⁻¹) := by
  obtain ⟨b, hb, hscale⟩ := exists_fixedHamiltonIvey_scale K
  refine ⟨b, hb, fun s v hvs x r hr hsize hR => ?_⟩
  exact sectional_of_fixedHamiltonIvey_small_scale _ x hr hK
    ((hscale v r v.2.1 hr.le hsize).trans
      (le_add_of_nonneg_left Hp.pinchingShift_pos.le))
    (fixedHamiltonIvey_prefix Hp s v hvs x) hR

end DifferentialGeometry.RicciFlow.LongTime
