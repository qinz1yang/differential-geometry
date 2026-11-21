module

public import DifferentialGeometry.Analysis.Integration.Gaussian.VolumeTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Analysis.Integration

def universalKappaTheta : ℝ :=
  Classical.choose (exists_collapsedVolumeTail_small (27 / 2))

def universalKappaConstant : ℝ :=
  (4 * Real.pi * universalKappaTheta) ^ (3 / 2 : ℝ) *
    Real.exp (-((27 / 2 : ℝ) * universalKappaTheta)) * Real.exp (-1) / 4

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
