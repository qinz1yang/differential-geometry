module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Tail
public import DifferentialGeometry.Geometry.Metric.Family.RicciTowerTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.Family.UniformComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact

public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Estimates

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Estimates.metric_covariant_bounds_of_local_curvature_bounds
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ico a b ⊆ D.regular)
    {U : Set M} (hU : IsOpen U) (hUc : IsCompact (closure U))
    (gRef : SmoothRiemannianMetric I M) (C : ℕ → ℝ)
    (hcurv : ∀ m : ℕ, ∀ t ∈ Set.Ico a b, ∀ x ∈ U,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S m t x) ≤ C m)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ r : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ico a b, ∀ x ∈ K,
      metricCovDerivNorm (I := I) r (S.metric t) gRef x ≤ B := by
  classical
  obtain ⟨L, hL, hmet⟩ := DifferentialGeometry.Geometry.Metric.metricFamily_uniform_comparison_on_compact_carrier
    (fun t => S.metric t) hS.smoothMetric isCompact_Icc hslab gRef hUc
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have heq (t : ℝ) (ht : t ∈ Set.Ico a b) :
      MetricUniformEquivalentOn (I := I) U gRef (S.metric t) (L ^ 2) := by
    refine ⟨hL2, ?_⟩
    intro x hx v
    have hh := hmet t ⟨ht.1, ht.2.le⟩ x (subset_closure hx) v
    refine ⟨?_, hh.2⟩
    exact (inv_mul_le_iff₀ (zero_lt_one.trans_le hL2)).mpr hh.1
  let gSeq : ℕ → ℝ → SmoothRiemannianMetric I M := fun _ t => S.metric t
  have hequiv (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) :
      MetricUniformEquivalentOnWindow (I := I) U a ψ gRef gSeq (fun _ => L ^ 2) :=
    fun _ t ht => heq t ⟨ht.1, ht.2.trans_lt hψ.2⟩
  choose init hinit using fun q => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) hUc q
    (S.metric a) gRef
  have hev (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) (q : ℕ) :
      ∀ i : ℕ, ∀ x : M, ∀ s ∈ Set.Icc a ψ,
        ∀ v : Fin (q + 2) → TangentSpace I x,
          HasDerivAt (fun t => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i t) gRef q x v)
            (((-2 : ℝ) • DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (I := I) gSeq gRef q i s x) v) s := by
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.hevComp_of_solutions (I := I) (β := a) (ψ := ψ) (N := q)
      (fun _ => D) (fun _ => S) (fun _ => hS) (fun _ _ => rfl)
      (fun _ t ht => hreg ⟨ht.1, ht.2.trans_lt hψ.2⟩)
      (fun _ p hp V x₀ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTowerSwap_regularity (I := I) gRef S hS q
        (fun {_t} ht => D.regular_isOpen.mem_nhds ht) p hp V x₀)
  let A : ℕ → ℝ := fun q =>
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) * max (C q) 0
  have hA0 (q : ℕ) : 0 ≤ A q := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  have hric (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ico a b) (x : M) (hx : x ∈ U) :
      Real.sqrt (normSq0S (I := I) (S.metric t) x (2 + q)
        (Bounds.ricCovTower (I := I) (S.metric t) (S.metric t) q x)) ≤ A q := by
    calc
      _ ≤ Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2) *
          normSq0S (I := I) (S.metric t) x (4 + q)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t q x)) :=
        Real.sqrt_le_sqrt (DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le S t q x)
      _ = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) *
          Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S q t x) := by
        rw [Real.sqrt_mul (by positivity)]
        rfl
      _ ≤ A q := mul_le_mul_of_nonneg_left
        ((hcurv q t ht x hx).trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  intro r
  by_cases hr : r = 0
  · subst r
    refine ⟨L ^ 2 * Real.sqrt (Module.finrank ℝ E : ℝ), by positivity, ?_⟩
    intro t ht x hx
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covOrder_zero_le (S.metric t) gRef (heq t ht) x (hKU hx)
  let KShi := ∑ q ∈ Finset.range (r + 1), A q
  have hKShi : 0 ≤ KShi := Finset.sum_nonneg fun q _ => hA0 q
  have hShi (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) :
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn (I := I) U a ψ gSeq r KShi := by
    intro q hq _ t ht x hx
    exact (hric q t ⟨ht.1, ht.2.trans_lt hψ.2⟩ x hx).trans
      (Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_range.mpr (by omega)))
  obtain ⟨B, hB⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.covOrder_Ico_tail (I := I) hK hU hKU r (L ^ 2) hL2
    KShi hKShi (fun q => max (init q) 0) (fun q => le_max_right _ _)
    (b - a) (fun _ => L ^ 2) hequiv (fun _ _ => le_rfl) hShi
    (fun ψ hψ q _ _ i x _ => hev ψ hψ q i x)
    (fun q _ _ _ x hx => (hinit q x (subset_closure hx)).trans (le_max_left _ _))
    (fun t ht => by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
    r (by omega) le_rfl
  exact ⟨max B 0, le_max_right _ _, fun t ht x hx =>
    (hB 0 t ht x hx).trans (le_max_left _ _)⟩

end DifferentialGeometry.RicciFlow.Estimates
