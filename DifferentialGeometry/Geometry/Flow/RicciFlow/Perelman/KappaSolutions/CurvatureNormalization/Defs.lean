module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
public import DifferentialGeometry.Geometry.Neck.ModelWitness
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold ContDiff BigOperators

universe u uE uH

theorem parabolicTime_nonpos {t0 Q s : ℝ} (ht0 : t0 ≤ 0) (hQ : 0 < Q)
    (hs : s ≤ 0) : parabolicTime t0 Q s ≤ 0 :=
  add_nonpos ht0 (div_nonpos_of_nonpos_of_nonneg hs hQ.le)

theorem parabolicTime_neg {t0 Q s : ℝ} (ht0 : t0 ≤ 0) (hQ : 0 < Q)
    (hs : s < 0) : parabolicTime t0 Q s < 0 :=
  add_neg_of_nonpos_of_neg ht0 (div_neg_of_neg_of_pos hs hQ)

section Solution

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

def curvatureNormalizedSolution (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t0 Q : ℝ) (hQ : 0 < Q) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M) :=
  (parabolicSolution S t0 Q hQ)

variable [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M]

variable [T2Space M]

theorem isSolutionOn_curvatureNormalizedSolution
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hcar : D.carrier = Set.Iic 0) (hreg : D.regular = Set.Iio 0)
    (t0 Q : ℝ) (hQ : 0 < Q) (ht0 : t0 ∈ D.carrier) :
    IsSolutionOn (curvatureNormalizedSolution S t0 Q hQ) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) := by
  have ht0le : t0 ≤ 0 := by simpa only [hcar, Set.mem_Iic] using ht0
  apply isSolutionOn_timeRestrict (parabolicSolution_isSolutionOn S hS t0 Q hQ ht0)
  · intro s hs
    change parabolicTime t0 Q s ∈ D.carrier
    rw [hcar]
    exact parabolicTime_nonpos ht0le hQ hs
  · intro s hs
    change parabolicTime t0 Q s ∈ D.regular
    rw [hreg]
    exact parabolicTime_neg ht0le hQ hs

end Solution

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval}
  (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance normalizationTopologyDefs : TopologicalSpace F.M := F.topology
local instance normalizationChartedDefs : ChartedSpace H F.M := F.charted
local instance normalizationSmoothDefs : IsManifold I ∞ F.M := F.smooth
local instance normalizationC1Defs : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance normalizationSigmaCompactDefs : SigmaCompactSpace F.M := F.sigmaCompact
local instance normalizationT2Defs : T2Space F.M := F.t2
local instance normalizationTangentT2Defs : T2Space (TangentBundle I F.M) := F.t2TangentBundle

def curvatureNormalizedFlow
    (hcar : D.carrier = Set.Iic 0) (hreg : D.regular = Set.Iio 0)
    (t0 Q : ℝ) (hQ : 0 < Q) (ht0 : t0 ∈ D.carrier) (x0 : F.M) :
    PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval where
  M := F.M
  topology := F.topology
  charted := F.charted
  smooth := F.smooth
  sigmaCompact := F.sigmaCompact
  t2 := F.t2
  t2TangentBundle := F.t2TangentBundle
  basepoint := x0
  S := curvatureNormalizedSolution F.S t0 Q hQ
  isSolution := isSolutionOn_curvatureNormalizedSolution
    F.S F.isSolution hcar hreg t0 Q hQ ht0

end Pointed

section RetainedEvent

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : Analysis.TimeInterval.RealTimeInterval}
  (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance retainedNormalizationTopologyDefs : TopologicalSpace F.M := F.topology
local instance retainedNormalizationChartedDefs : ChartedSpace H F.M := F.charted
local instance retainedNormalizationSmoothDefs : IsManifold I ∞ F.M := F.smooth
local instance retainedNormalizationC1Defs : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance retainedNormalizationSigmaCompactDefs : SigmaCompactSpace F.M := F.sigmaCompact
local instance retainedNormalizationT2Defs : T2Space F.M := F.t2
private local instance retainedNormalizationTangentT2Defs : T2Space (TangentBundle I F.M) :=
  F.t2TangentBundle

end RetainedEvent

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
