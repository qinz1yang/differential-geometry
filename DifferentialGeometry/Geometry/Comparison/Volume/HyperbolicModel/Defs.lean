module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace VolumeComparison

def hyperbolicSn (q r : ℝ) : ℝ :=
  if q = 0 then r else Real.sinh (q * r) / q

def hyperbolicSnDeriv (q r : ℝ) : ℝ :=
  if q = 0 then 1 else Real.cosh (q * r)

def hyperbolicDensity (q : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  hyperbolicSn q r ^ d

def hyperbolicDensityDeriv (q : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) * hyperbolicSn q r ^ (d - 1) * hyperbolicSnDeriv q r

def hyperbolicMeanCurv (q : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  (d : ℝ) * hyperbolicSnDeriv q r / hyperbolicSn q r

end VolumeComparison
end Riemannian
end Geometry
end DifferentialGeometry

end
