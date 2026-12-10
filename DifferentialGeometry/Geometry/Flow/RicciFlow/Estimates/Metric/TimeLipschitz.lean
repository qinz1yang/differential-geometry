module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TimeRegularity
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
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
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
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

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.RicciFlow.Estimates.metric_time_lipschitz_of_local_bounds
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hreg : Set.Ico a b ⊆ D.regular)
    {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (gRef : SmoothRiemannianMetric I M) {B : ℝ} (hB : 1 ≤ B)
    (heq : ∀ t ∈ Set.Ico a b,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) U gRef (S.metric t) B)
    (N : ℕ) (C : ℕ → ℝ)
    (hC : ∀ q ≤ N, ∀ t ∈ Set.Ico a b, ∀ x ∈ U,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (S.metric t) gRef x ≤ C q)
    {KShi : ℝ} (hKShi : 0 ≤ KShi)
    (hShi : ∀ ψ ∈ Set.Ico a b,
      MovingShiBoundOn (I := I) U a ψ (fun _ t => S.metric t) N KShi) :
    ∀ q ≤ N, ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Ico a b, ∀ t ∈ Set.Ico a b,
      ∀ x ∈ K, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q (S.metric s) (S.metric t) gRef x
        ≤ L * |s - t| := by
  let gSeq : ℕ → ℝ → SmoothRiemannianMetric I M := fun _ t => S.metric t
  intro q hq
  have hev (ψ : ℝ) (hψ : ψ ∈ Set.Ico a b) :
      ∀ x : M, ∀ r ∈ Set.Icc a ψ, ∀ v : Fin (q + 2) → TangentSpace I x,
        HasDerivAt (fun t => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (S.metric t) gRef q x v)
          (((-2 : ℝ) • nablaRicReal (I := I) gSeq gRef q 0 r x) v) r := by
    exact (hevComp_of_solutions (I := I) (β := a) (ψ := ψ) (N := q)
      (fun _ => D) (fun _ => S) (fun _ => hS) (fun _ _ => rfl)
      (fun _ t ht => hreg ⟨ht.1, ht.2.trans_lt hψ.2⟩)
      (fun _ p hp V x₀ => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.solutionTowerSwap_regularity (I := I) gRef S hS q
        (fun {_t} ht => D.regular_isOpen.mem_nhds ht) p hp V x₀)) 0
  have hric : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Ico a b, ∀ x ∈ K,
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gRef x (q + 2)
        ((-2 : ℝ) • nablaRicReal (I := I) gSeq gRef q 0 t x)) ≤ L := by
    by_cases hzero : q = 0
    · subst q
      refine ⟨2 * (Real.sqrt (B ^ 2) * KShi), by positivity, ?_⟩
      intro t ht x hx
      have hsym := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (I := I) (heq t ht)
      have hcomp := Coordinates.sqrt_normSq0S_le_of_metric_equiv (I := I)
        (g := S.metric t) (h := gRef) x 2 hB
        (fun v => hsym.2 x (hKU hx) v)
        (Bounds.ricCovTower (I := I) (S.metric t) gRef 0 x)
      have hmove := hShi t ht 0 (Nat.zero_le N) 0 t ⟨ht.1, le_rfl⟩ x (hKU hx)
      rw [sqrt_normSq0S_smul, nablaRicReal_normSq]
      norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left
        (hcomp.trans (mul_le_mul_of_nonneg_left hmove (Real.sqrt_nonneg _))) (by norm_num)
    · obtain ⟨A, B₀, hA, hB₀, hbound⟩ := ric_bound_const (I := I)
        hK hU hKU q (by omega) B hB C KShi hKShi
      refine ⟨2 * (A * max (C q) 0 + B₀), by positivity, ?_⟩
      intro t ht x hx
      have hb := hbound (β := a) (ψ := t) (gSeq := gSeq) (fun _ => B)
        (fun _ r hr => heq r ⟨hr.1, hr.2.trans_lt ht.2⟩)
        (fun _ _ => le_rfl)
        (fun r _ hr _ s hs y hy => hC r (by omega) s
          ⟨hs.1, hs.2.trans_lt ht.2⟩ y hy)
        (fun r hr => hShi t ht r (hr.trans hq)) 0 t ⟨ht.1, le_rfl⟩ x hx
      rw [sqrt_normSq0S_smul]
      norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left
        (hb.trans (add_le_add (mul_le_mul_of_nonneg_left
          ((hC q hq t ht x (hKU hx)).trans (le_max_left _ _)) hA) le_rfl)) (by norm_num)
  obtain ⟨L, hL, hric⟩ := hric
  refine ⟨L, hL, ?_⟩
  intro s hs t ht x hx
  let ψ := max s t
  have hψ : ψ ∈ Set.Ico a b :=
    ⟨hs.1.trans (le_max_left _ _), max_lt hs.2 ht.2⟩
  exact DifferentialGeometry.Geometry.Metric.Convergence.Time.timeLipschitz_of_hasDerivAt (I := I) gRef q (fun r => S.metric r)
    (fun r y => (-2 : ℝ) • nablaRicReal (I := I) gSeq gRef q 0 r y) K a ψ L
    (fun y _ r hr => hev ψ hψ y r hr)
    (fun y hy r hr => hric r ⟨hr.1, hr.2.trans_lt hψ.2⟩ y hy)
    s ⟨hs.1, le_max_left _ _⟩ t ⟨ht.1, le_max_right _ _⟩ x hx

end DifferentialGeometry.RicciFlow.Estimates
