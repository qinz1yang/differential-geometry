module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TimeLipschitz
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

open Set
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem exists_metric_extension_covariant_derivative_bound_on_closed_interval
    {X : Foundations.PointedFlowSeq (I := I)} {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold (I := I)}
    {subseq : ℕ → ℕ} (Φ : Foundations.PointedCGHMaps (I := I) X P subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {a b : ℝ} (hslab : Icc a b ⊆ X.D.carrier)
    (hregular : Ico a b ⊆ X.D.regular) (i : ℕ)
    {K : Set P.M} (hK : letI : TopologicalSpace P.M := P.topology; IsCompact K)
    (p : ℕ) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ∃ C : ℝ, 0 < C ∧ ∀ q ≤ p, ∀ t ∈ Icc a b, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt Φ R bf hsrc i t) R x ≤ C := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  choose C hC using fun q : ℕ =>
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn hK q (gSeqExt Φ R bf hsrc i a) R
  let B : ℝ := ∑ q ∈ Finset.range (p + 1), max (C q) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun q _ => le_max_right _ _
  have hbaseBound (q : ℕ) (hq : q ≤ p) (x : P.M) (hx : x ∈ K) :
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q (gSeqExt Φ R bf hsrc i a) R x ≤ B := by
    have hqb : C q ≤ B := (le_max_left _ _).trans
      (Finset.single_le_sum (fun j _ => le_max_right (C j) 0)
        (Finset.mem_range.mpr (by omega)))
    exact (hC q x hx).trans hqb
  by_cases hab : a < b
  · obtain ⟨L, hL, hlip⟩ :=
      exists_metric_extension_time_lipschitz_constant_on_closed_interval
        Φ R bf hsrc htgt hab hslab hregular i K hK p
    exact DifferentialGeometry.Geometry.Metric.Convergence.Time.exists_metricCovDerivNorm_bound_on_closed_interval
      (g := fun t => gSeqExt Φ R bf hsrc i t) R hab.le p hlip hbaseBound
  · have hba : b ≤ a := le_of_not_gt hab
    refine ⟨B + 1, by positivity, ?_⟩
    intro q hq t ht x hx
    have htEq : t = a := le_antisymm (ht.2.trans hba) ht.1
    rw [htEq]
    exact (hbaseBound q hq x hx).trans (by linarith)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
