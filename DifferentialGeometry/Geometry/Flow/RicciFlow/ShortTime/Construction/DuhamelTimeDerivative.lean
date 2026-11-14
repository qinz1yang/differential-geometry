module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode
public import DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
public import DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.Basic
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

open DifferentialGeometry.RicciFlow.Pullback

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem duhamel_integral_time_deriv
    (lam : ℝ) (f : ℝ → ℝ) {T : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    HasDerivAt (fun s : ℝ => perModeConvolution lam f s)
      (-lam * perModeConvolution lam f t + f t) t := by
  have h := DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.perModeConvolution_hasDerivAt_of_continuousOn
    (lam := lam) hf ht
  convert h using 1
  ring

end DifferentialGeometry.RicciFlow
