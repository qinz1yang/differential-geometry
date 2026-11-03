module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Cartan
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic

namespace DifferentialGeometry.Analysis.Spectral

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem rawTensorConnLap_spectralCoefficient
    (g_bg : SmoothRiemannianMetric I M)
    (Tsm : Integral.L2.SmoothCcTensor g_bg 0 2)
    (i : Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx (I := I) (M := M) g_bg 0 2) :
    tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g_bg)
        (Integral.L2.SmoothCcTensor.toL2 (rawTensorConnLapSmooth (I := I) g_bg 0 2 Tsm)) i =
      (- Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda (I := I) (M := M) i) *
        tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g_bg)
          (Integral.L2.SmoothCcTensor.toL2 Tsm) i := by
  exact rawLap_coeff (I := I) (M := M) g_bg 2
    (hCompact (I := I) (M := M) g_bg) Tsm i

end DifferentialGeometry.Analysis.Spectral
