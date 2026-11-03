module

public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Convolution Pointwise

namespace DifferentialGeometry.Analysis.Convolution

theorem tsupport_convolution_subset_cthickening
    {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    {μ : Measure G} {f g : G → ℝ} {ε : ℝ}
    (hg : tsupport g ⊆ Metric.closedBall 0 ε) :
    tsupport (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) ⊆
      Metric.cthickening ε (tsupport f) := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  have hx' : x ∈ Function.support g + Function.support f :=
    MeasureTheory.support_convolution_subset_swap
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (f := f) (g := g) (μ := μ) hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  refine Metric.mem_cthickening_of_dist_le (a + b) b ε (tsupport f)
    (subset_closure hb) ?_
  have ha' : a ∈ Metric.closedBall (0 : G) ε := hg (subset_closure ha)
  simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using ha'

end DifferentialGeometry.Analysis.Convolution
