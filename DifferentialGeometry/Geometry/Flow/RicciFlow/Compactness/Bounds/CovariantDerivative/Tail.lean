module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real

public section

open DifferentialGeometry.RicciFlow


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative


open scoped _root_.Manifold ContDiff _root_.Topology
open _root_.Bundle


variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem covOrder_stage_const
    [Module.Finite ℝ E]
    {K U : Set M} {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat) (hN : 1 ≤ N)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (Cg : Nat → Real)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (initialC : Real) (hinitC0 : 0 ≤ initialC)
    (timeRadius : Real) :
    ∃ Cw : Real,
      ∀ {β ψ t0 : Real}
        {gSeq : Nat → Real → SmoothRiemannianMetric I M}
        (B : Real → Real)
        (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : ∀ r : Nat, 1 ≤ r → r < N →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : Ricci.MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
        (_ht0 : t0 ∈ Set.Icc β ψ)
        (_hevComp : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
          ∀ v : Fin (N + 2) → TangentSpace I x,
            HasDerivAt
              (fun r : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r) gRef N x v)
              (((-2 : Real) • Ricci.nablaRicReal (I := I) gSeq gRef N i s x) v) s)
        (_hinit : ∀ i : Nat, ∀ x : M, x ∈ K →
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) N (gSeq i t0) gRef x ≤ initialC)
        (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N Cw := by
  exact Ricci.cov_order_stage_bound (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
    initialC hinitC0 timeRadius

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem covOrder_tower_const
    [Module.Finite ℝ E]
    {K U : Set M} {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (initialC : Nat → Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (timeRadius : Real) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∃ Cw : Real,
        ∀ {β ψ t0 : Real}
          {gSeq : Nat → Real → SmoothRiemannianMetric I M}
          (B : Real → Real)
          (_hequiv : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
          (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
          (_hShi : Ricci.MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
          (_ht0 : t0 ∈ Set.Icc β ψ)
          (_hev : ∀ q : Nat, 1 ≤ q → q ≤ N →
            ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
              ∀ v : Fin (q + 2) → TangentSpace I x,
                HasDerivAt
                  (fun r' : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r') gRef q x v)
                  (((-2 : Real) • Ricci.nablaRicReal (I := I) gSeq gRef q i s x) v) s)
          (_hinit : ∀ q : Nat, 1 ≤ q → q ≤ N →
            ∀ i : Nat, ∀ x ∈ U,
              DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq i t0) gRef x ≤ initialC q)
          (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
          DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  exact Ricci.cov_order_tower_bound (I := I) hKc hU hKU N Bmax hBmax1 KShi hKShi0
    initialC hinitC0 timeRadius

omit [Module.Finite ℝ E] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem covOrder_Ico_tail
    [Module.Finite ℝ E]
    {K U : Set M} {t0 omega : Real}
    {gSeq : Nat → Real → SmoothRiemannianMetric I M}
    {gRef : SmoothRiemannianMetric I M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (N : Nat)
    (Bmax : Real) (hBmax1 : 1 ≤ Bmax)
    (KShi : Real) (hKShi0 : 0 ≤ KShi)
    (initialC : Nat → Real) (hinitC0 : ∀ r : Nat, 0 ≤ initialC r)
    (timeRadius : Real)
    (B : Real → Real)
    (hequiv : ∀ ψ ∈ Set.Ico t0 omega,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOnWindow (I := I) U t0 ψ gRef gSeq B)
    (hBmax : ∀ t ∈ Set.Ico t0 omega, B t ≤ Bmax)
    (hShi : ∀ ψ ∈ Set.Ico t0 omega,
      Ricci.MovingShiBoundOn (I := I) U t0 ψ gSeq N KShi)
    (hev : ∀ ψ ∈ Set.Ico t0 omega, ∀ q : Nat, 1 ≤ q → q ≤ N →
      ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc t0 ψ,
        ∀ v : Fin (q + 2) → TangentSpace I x,
          HasDerivAt
            (fun r' : Real => DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv (I := I) (gSeq i r') gRef q x v)
            (((-2 : Real) • Ricci.nablaRicReal (I := I) gSeq gRef q i s x) v) s)
    (hinit : ∀ q : Nat, 1 ≤ q → q ≤ N →
      ∀ i : Nat, ∀ x ∈ U,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) q (gSeq i t0) gRef x ≤ initialC q)
    (htime : ∀ t ∈ Set.Ico t0 omega, |t - t0| ≤ timeRadius) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∃ Cw : Real, ∀ i : Nat, ∀ s ∈ Set.Ico t0 omega,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricCovDerivOrderBoundOn (I := I) K r (gSeq i s) gRef Cw := by
  intro r h1 hrN
  obtain ⟨Cw, hCw⟩ := Ricci.cov_order_tower_bound (I := I) hKc hU hKU N
    Bmax hBmax1 KShi hKShi0 initialC hinitC0 timeRadius r h1 hrN
  refine ⟨Cw, ?_⟩
  intro i s hs
  obtain ⟨ψ, hsψ, hψω⟩ := exists_between hs.2
  have hψ : ψ ∈ Set.Ico t0 omega := ⟨le_trans hs.1 hsψ.le, hψω⟩
  have hsIcc : s ∈ Set.Icc t0 ψ := ⟨hs.1, hsψ.le⟩
  have hwindow := hCw B (hequiv ψ hψ)
    (fun t ht => hBmax t ⟨ht.1, lt_of_le_of_lt ht.2 hψω⟩)
    (hShi ψ hψ) ⟨le_rfl, hψ.1⟩ (hev ψ hψ) hinit
    (fun t ht => htime t ⟨ht.1, lt_of_le_of_lt ht.2 hψω⟩)
  exact hwindow i s hsIcc


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative
