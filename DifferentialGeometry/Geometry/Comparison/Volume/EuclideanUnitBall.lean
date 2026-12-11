module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
public import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

theorem euclideanUnitBallVolume_three :
    _root_.DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 =
      ENNReal.ofReal (4 * Real.pi / 3) := by
  simp only [_root_.DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume,
    EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, mul_comm Real.pi 4]

theorem euclideanUnitBallVolume_three_ge_one_half :
    ENNReal.ofReal (1 / 2) ≤
      _root_.DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 := by
  rw [euclideanUnitBallVolume_three]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_gt_three])

end DifferentialGeometry.Geometry.Comparison.Volume

section

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

local instance flatThreeSpaceMeasurable :
    MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
local instance flatThreeSpaceBorel : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩

theorem flatUnitBallVolume_three :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 := by
  rw [DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_three]
  have h := InnerProductSpace.volume_ball_of_dim_odd (E := EuclideanSpace ℝ (Fin 3)) (k := 1)
    (by simp) (0 : EuclideanSpace ℝ (Fin 3)) 1
  rw [h]
  norm_num [Nat.doubleFactorial]
  ring_nf

theorem euclideanMetric_ball_volume (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (euclideanMetric (E := EuclideanSpace ℝ (Fin 3)))
        (riemannianBallOf (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
          (euclideanMetric (E := EuclideanSpace ℝ (Fin 3))) c r)
      = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3 *
        ENNReal.ofReal (r ^ 3) := by
  rw [riemannianBallOf_euclideanMetric c hr, riemannianVolumeMeasure_euclideanMetric]
  have hball := MeasureTheory.Measure.addHaar_ball_of_pos
    (E := EuclideanSpace ℝ (Fin 3)) (μ := MeasureTheory.volume) c hr
  rw [hball]
  rw [flatUnitBallVolume_three, finrank_euclideanSpace, Fintype.card_fin]
  rw [mul_comm]

end DifferentialGeometry.Geometry.Comparison.Volume

end
end
