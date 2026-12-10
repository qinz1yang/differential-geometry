module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.Approximation.EuclideanProductScale

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Scaling

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [mY : MetricSpace Y]

def rescaleProdIsometryEquiv (c : ℝ) (hc : 0 < c) :
    @IsometryEquiv (WithLp 2 (E × Y)) (WithLp 2 (E × Y))
      ((inferInstance : MetricSpace (WithLp 2 (E × Y))).rescale c hc).toPseudoEMetricSpace
      (MetricSpace.scaledProduct inferInstance mY c hc).toPseudoEMetricSpace :=
  IsometryEquiv.normedProdRescale (A := Y) c hc 0

theorem rescaleProdIsometryEquiv_apply (c : ℝ) (hc : 0 < c)
    (x : WithLp 2 (E × Y)) :
    rescaleProdIsometryEquiv (E := E) (Y := Y) c hc x = WithLp.toLp 2 (c • x.fst, x.snd) := by
  rw [rescaleProdIsometryEquiv, IsometryEquiv.normedProdRescale_apply]
  simp

end DifferentialGeometry.Geometry.Metric.Scaling
