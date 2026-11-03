module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.LowerAllUpperIndices
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.FlowMetricBall

open Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.Analysis.Parabolic
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

def shiUnitError (d : Nat) (T : Real) : Real :=
  let dR : Real := d
  let Lambda : Real := dR ^ 2
  let a : Real := 4
  let U : Real := Real.exp (Lambda * T)
  let Csq := Classical.choose
    DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_sq
  let Ceta := Classical.choose
    DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_bounds
  Csq * a ^ 2 * U ^ 2 +
    Ceta * (2 * (dR - 1) * a ^ 2 * U ^ 2 +
      a * U * Real.sqrt ((dR - 1) * Lambda) + a ^ 2 * U ^ 2)

end DifferentialGeometry.RicciFlow.Perelman.FlowMetricBall
