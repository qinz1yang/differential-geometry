module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCurvatureBounds
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance ancientBoundsTopology : TopologicalSpace F.M := F.topology
local instance ancientBoundsCharted : ChartedSpace H F.M := F.charted
local instance ancientBoundsSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientBoundsC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := (∞ : WithTop ℕ∞))
    (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
local instance ancientBoundsT2 : T2Space F.M := F.t2
private local instance ancientBoundsTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle
private local instance ancientBoundsSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem ancientTimeInterval_slab_not_regular {tau : ℝ} (htau : 0 < tau) :
    ¬ (Set.Icc (0 - tau) 0 ⊆ Neck.ancientTimeInterval.regular) := by
  intro hslab
  exact DifferentialGeometry.Geometry.Neck.not_ancientTimeInterval_zero_mem_regular (hslab ⟨by linarith, le_rfl⟩)

omit [I.Boundaryless] in
theorem ancientKappa_rmNormSqBounded_finrank {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) :
    ∃ K : ℝ, ∀ t ∈ D.carrier, ∀ x : F.M,
      normSq0S (I := I) (F.S.metric t) x 4 (F.S.rm04 t x) ≤ K := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  refine ⟨((Module.finrank ℝ E : ℝ) ^ 2 * C) ^ 2, ?_⟩
  intro t ht x
  have hle := hF.rmNorm_le_scalar t ht x
  have hscalar : F.S.scalar t x ≤ C := (hC t ht x).2
  have hsqrt : Real.sqrt (F.rmNormSq (I := I) t x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * C :=
    hle.trans (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _))
  have hnonneg : 0 ≤ F.rmNormSq (I := I) t x := by
    simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family] using
      normSq0S_nonneg (I := I) (F.S.metric t) x 4 (F.S.rm04 t x)
  have hsq : Real.sqrt (F.rmNormSq (I := I) t x) ^ 2 = F.rmNormSq (I := I) t x :=
    Real.sq_sqrt hnonneg
  have hfinal : F.rmNormSq (I := I) t x ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 * C) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (F.rmNormSq (I := I) t x)]
  simpa only [PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
    metricRm04_apply] using hfinal

omit [I.Boundaryless] in
theorem ancientKappa_regularSlabBound_finrank {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (a b : ℝ)
    (hslab : Set.Icc a b ⊆ D.regular) :
    ∃ K : ℝ, ∀ t ∈ Set.Icc a b, ∀ z : F.M,
      normSq0S (I := I) (F.S.metric t) z 4 (F.S.rm04 t z) ≤ K := by
  obtain ⟨K, hK⟩ := ancientKappa_rmNormSqBounded_finrank (I := I) F hF
  exact ⟨K, fun t ht z => hK t (D.regular_subset (hslab ht)) z⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
