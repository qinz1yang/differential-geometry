module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Solution.TimeRegularity
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TerminalCovariantBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.CovariantBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.TimeLipschitz
public import DifferentialGeometry.Geometry.Metric.Family.UniformComparison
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

namespace DifferentialGeometry.RicciFlow.Compactness.Metric

open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem exists_local_metric_time_lipschitz_before_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (L : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧ (∀ q, 0 ≤ L q) ∧
      ∀ q : ℕ, ∀ s ∈ Set.Ico c b, ∀ t ∈ Set.Ico c b, ∀ x ∈ closure U,
        metricDerivNorm (I := I) q (S.metric s) (S.metric t) (S.metric c) x
          ≤ L q * |s - t| := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, d, C₀, hV, hpV, hVc, had, hdb, hcurv⟩ :=
    Estimates.Shi.exists_local_curvature_derivative_bounds_before_terminal S hS hab hslab hreg p
  obtain ⟨K₁, hK₁, hpK₁, hK₁V⟩ := exists_compact_between isCompact_singleton hV
    (Set.singleton_subset_iff.mpr hpV)
  obtain ⟨K₂, hK₂, hpK₂, hK₂₁⟩ := exists_compact_between isCompact_singleton
    isOpen_interior hpK₁
  let c := (d + b) / 2
  have hdc : d < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hcbslab : Set.Icc c b ⊆ D.carrier :=
    fun t ht => hslab ⟨had.le.trans (hdc.le.trans ht.1), ht.2⟩
  have hcbreg : Set.Ico c b ⊆ D.regular :=
    fun t ht => hreg ⟨had.trans (hdc.trans_le ht.1), ht.2⟩
  have hbound := _root_.DifferentialGeometry.RicciFlow.Estimates.metric_covariant_bounds_of_local_curvature_bounds S hS hcbslab hcbreg
    hV hVc (S.metric c) C₀
    (fun m t ht x hx => hcurv m t ⟨hdc.trans_le ht.1, ht.2⟩ x hx) hK₁ hK₁V
  choose C _hC0 hC using hbound
  obtain ⟨B, hB, hmet⟩ := DifferentialGeometry.Geometry.Metric.metricFamily_uniform_comparison_on_compact_carrier
    (fun t => S.metric t) hS.smoothMetric isCompact_Icc hcbslab (S.metric c) hK₁
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have heq (t : ℝ) (ht : t ∈ Set.Ico c b) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn (I := I) (interior K₁) (S.metric c)
        (S.metric t) (B ^ 2) := by
    refine ⟨hB2, ?_⟩
    intro x hx v
    have hh := hmet t ⟨ht.1, ht.2.le⟩ x (interior_subset hx) v
    exact ⟨(inv_mul_le_iff₀ (zero_lt_one.trans_le hB2)).mpr hh.1, hh.2⟩
  let A : ℕ → ℝ := fun q =>
    Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + q) + 2)) * max (C₀ q) 0
  have hA0 (q : ℕ) : 0 ≤ A q := mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)
  have hric (q : ℕ) (t : ℝ) (ht : t ∈ Set.Ico c b) (x : M) (hx : x ∈ interior K₁) :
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
        ((hcurv q t ⟨hdc.trans_le ht.1, ht.2⟩ x (hK₁V (interior_subset hx))).trans
          (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hlip (q : ℕ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Ico c b, ∀ t ∈ Set.Ico c b,
      ∀ x ∈ K₂, metricDerivNorm (I := I) q (S.metric s) (S.metric t)
        (S.metric c) x ≤ L * |s - t| := by
    let KShi := ∑ r ∈ Finset.range (q + 1), A r
    apply DifferentialGeometry.RicciFlow.Estimates.metric_time_lipschitz_of_local_bounds S hS hcbreg isOpen_interior hK₂ hK₂₁
      (S.metric c) hB2 heq q C
      (fun r _ t ht x hx => hC r t ht x (interior_subset hx))
      (KShi := KShi) (Finset.sum_nonneg fun r _ => hA0 r) ?_ q le_rfl
    intro ψ hψ r hr _ t ht x hx
    exact (hric r t ⟨ht.1, ht.2.trans_lt hψ.2⟩ x hx).trans
      (Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_range.mpr (by omega)))
  choose L hL hLip using hlip
  have hclosure : closure (interior K₂) ⊆ K₂ :=
    closure_minimal interior_subset hK₂.isClosed
  exact ⟨interior K₂, c, L, isOpen_interior, hpK₂ (Set.mem_singleton p),
    hK₂.of_isClosed_subset isClosed_closure hclosure, had.trans hdc, hcb, hL,
    fun q s hs t ht x hx => hLip q s hs t ht x (hclosure hx)⟩

end DifferentialGeometry.RicciFlow.Compactness.Metric
