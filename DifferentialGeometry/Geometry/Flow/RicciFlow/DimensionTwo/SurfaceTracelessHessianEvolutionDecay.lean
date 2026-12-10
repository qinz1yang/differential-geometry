module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.FiniteTime.CurvatureBlowupRate
public import Mathlib.Order.CompletePartialOrder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianNormEvolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianNormRegularity
public import DifferentialGeometry.Analysis.Parabolic.PowerDecay
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : ℝ} {hT : 0 < T}

theorem surfaceFlow_tracelessHess_decay [CompactSpace M]
    [ConnectedSpace M] (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hfeq : ∀ t ∈ Ioo 0 T, ∀ x,
      ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
    {a : ℝ → ℝ} (hft : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => f s x)
      (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {c : ℝ}
    (hlow : ∀ t ∈ Ico 0 T, ∀ x, c ≤ S.scalar t x * (2 * (flowExtinctionTime S - t)))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) :
    ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x) ≤
        C * (flowExtinctionTime S - t) ^ c := by
  have hTT : T ≤ flowExtinctionTime S := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  refine DifferentialGeometry.Analysis.Parabolic.le_rpow_of_heat_subsolution
    (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Family.flowG S) hTT
    (u := fun s y => normSq0S (S.metric s) y 2 (Mf s y))
    (surfaceFlow_tracelessHess_normSq_contMDiffOn hdim S hS f hf hTT hfeq Mf hM)
    (fun t _ x => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg _ x 2 _) (fun t ht x => ?_)
    (fun t ht x => hlow t (Ioo_subset_Ico_self ht) x) ht₀
  refine ⟨_, surfaceFlow_tracelessHess_normSq_evolution hdim S hS hscal f hf hfeq hft Mf hM t ht
    x, ?_⟩
  have h := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (S.metric t) x (2 + 1)
    (iterCov (S.metric t) 2 (Mf t) 1 x)
  linarith

end DifferentialGeometry.Geometry
