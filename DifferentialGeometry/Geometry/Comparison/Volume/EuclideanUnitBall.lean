module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio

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
