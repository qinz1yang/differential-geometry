module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.Approximation.EuclideanProductScale

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.MetricGeometry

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

end DifferentialGeometry.MetricGeometry

namespace MetricSpace

variable {Y : Type*} [mY : MetricSpace Y]

def isometryEquiv_rescale_prod (c : ℝ) (hc : 0 < c) :
    @IsometryEquiv (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y))
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y))
      ((inferInstance : MetricSpace (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y))).rescale c hc).toPseudoEMetricSpace
      (MetricSpace.scaledProduct inferInstance mY c hc).toPseudoEMetricSpace :=
  DifferentialGeometry.MetricGeometry.rescaleProdIsometryEquiv
    (E := EuclideanSpace ℝ (Fin 2)) (Y := Y) c hc

theorem isometryEquiv_rescale_prod_apply (c : ℝ) (hc : 0 < c)
    (x : WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y)) :
    isometryEquiv_rescale_prod (Y := Y) c hc x = WithLp.toLp 2 (c • x.fst, x.snd) := by
  rw [isometryEquiv_rescale_prod,
    DifferentialGeometry.MetricGeometry.rescaleProdIsometryEquiv_apply]

end MetricSpace
