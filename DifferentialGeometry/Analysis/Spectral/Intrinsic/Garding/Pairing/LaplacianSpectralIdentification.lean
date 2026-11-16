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

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Pullback

open DifferentialGeometry.Analysis.Elliptic

namespace DifferentialGeometry.Analysis.Spectral

open Bundle
open scoped _root_.Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.DeTurck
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

end DifferentialGeometry.Analysis.Spectral
