module

public import DifferentialGeometry.Topology.ProjectiveSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology _root_.Manifold

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

def euclideanUnitBallVolume (n : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

def modelRadius (K t : ℝ) : ℝ :=
  if 0 < K then Real.sin (Real.sqrt K * t) / Real.sqrt K
  else if K = 0 then t
  else Real.sinh (Real.sqrt (-K) * t) / Real.sqrt (-K)

def modelRadiusDeriv (K t : ℝ) : ℝ :=
  if 0 < K then Real.cos (Real.sqrt K * t)
  else if K = 0 then 1
  else Real.cosh (Real.sqrt (-K) * t)

def modelDensity (K : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  modelRadius K t ^ d

def modelRadialVolume (K : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, modelDensity K d t

def modelDensityDeriv (K : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (d : ℝ) * modelRadius K t ^ (d - 1) * modelRadiusDeriv K t

def modelMeanCurv (K : ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  (d : ℝ) * modelRadiusDeriv K t / modelRadius K t

def modelArea (K : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) * euclideanUnitBallVolume n * modelRadius K t ^ (n - 1)

def modelVolume (K : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, modelArea K n t

def modelRadiusAdmissible (K r : ℝ) : Prop :=
  0 < r ∧ (0 < K → r < Real.pi / Real.sqrt K)

def modelVolumeAdmissible (K r : ℝ) : Prop :=
  0 ≤ r ∧ (0 < K → r ≤ Real.pi / Real.sqrt K)

section RoundProjectivePlaneVolume

open scoped EuclideanSpace

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance volumeMeasurableS2 : MeasurableSpace S2 := borel S2
private local instance volumeBorelS2 : BorelSpace S2 := ⟨rfl⟩
private local instance volumeMeasurableRP : MeasurableSpace RealProjectivePlane :=
  borel RealProjectivePlane
private local instance volumeBorelRP : BorelSpace RealProjectivePlane := ⟨rfl⟩

end RoundProjectivePlaneVolume

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
