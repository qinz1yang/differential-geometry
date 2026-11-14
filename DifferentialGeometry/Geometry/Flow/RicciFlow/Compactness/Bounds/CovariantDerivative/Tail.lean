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
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped _root_.Manifold ContDiff _root_.Topology
open _root_.Bundle DifferentialGeometry.Tensor0SBundle


section ZeroOrder

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [Module.Finite ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [IsManifold I 2 M] in
private theorem metricField_zero
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.metricTensorField (I := I) g x = metricTensor0S (I := I) g x := by
  ext v
  rw [Tensor0SBundle.metricTensorField_apply, metricTensor0S_apply]

omit [Module.Finite ℝ E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
private theorem covOrder_zero_point
    [Module.Finite ℝ E]
    (g gRef : SmoothRiemannianMetric I M) (x : M) {C : Real} (hC1 : 1 ≤ C)
    (hpair : ∀ v : TangentSpace I x,
      C⁻¹ * g.inner x v v ≤ gRef.inner x v v ∧
        gRef.inner x v v ≤ C * g.inner x v v) :
    metricCovDerivNorm (I := I) 0 g gRef x ≤
      C * Real.sqrt (Module.finrank Real E : Real) := by
  classical
  have hcomp := sqrt_normSq0S_le_of_metric_equiv
    (I := I) (g := g) (h := gRef) x 2 hC1 hpair (metricTensor0S (I := I) g x)
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  have hinv : Tensor0SBundle.MetricInverseInBasis (I := I) g x basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro a b
    simpa [Tensor0SBundle.identityInvMetric, Tensor0SBundle.diagonalInvMetric] using h' a b
  have hself :
      Tensor0SBundle.normSq0S (I := I) g x 2 (metricTensor0S (I := I) g x) =
        (Module.finrank Real E : Real) := by
    have hcard := normSq0S_metricTensor0S_eq_card (I := I) g basis
      (Tensor0SBundle.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) hinv
    have hfr : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
    rw [Fintype.card_fin, hfr] at hcard
    exact hcard
  have hcov :
      metricCovDerivNorm (I := I) 0 g gRef x =
        Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x 2
          (metricTensor0S (I := I) g x)) := by
    simp only [metricCovDerivNorm, metricCovDeriv_eq_covDerivOfField]
    change Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x 2
        (Tensor0SBundle.metricTensorField (I := I) g x)) =
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x 2
        (metricTensor0S (I := I) g x))
    rw [metricField_zero]
  have hC0 : (0 : Real) ≤ C := le_trans zero_le_one hC1
  have hsq : Real.sqrt (C ^ 2) = C := by
    rw [Real.sqrt_sq hC0]
  rw [hcov]
  calc
    Real.sqrt (Tensor0SBundle.normSq0S (I := I) gRef x 2
        (metricTensor0S (I := I) g x)) ≤
      Real.sqrt (C ^ 2) * Real.sqrt (Tensor0SBundle.normSq0S (I := I) g x 2
        (metricTensor0S (I := I) g x)) := hcomp
    _ = C * Real.sqrt (Module.finrank Real E : Real) := by rw [hsq, hself]

omit [Module.Finite ℝ E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I 2 M] in
omit [SigmaCompactSpace M] in
theorem covOrder_zero_le
    [Module.Finite ℝ E]
    {K : Set M} (g gRef : SmoothRiemannianMetric I M) {C : Real}
    (hEq : MetricUniformEquivalentOn (I := I) K gRef g C) :
    MetricCovDerivOrderBoundOn (I := I) K 0 g gRef
      (C * Real.sqrt (Module.finrank Real E : Real)) := by
  intro x hx
  have hsymm := metricUniformEquivalentOn_symm (I := I) hEq
  exact covOrder_zero_point (I := I) g gRef x hEq.1 (hsymm.2 x hx)

end ZeroOrder

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

omit [Module.Finite ℝ E] [I.Boundaryless] [IsManifold I 1 M] [IsManifold I 2 M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I] in
omit [SigmaCompactSpace M] in
theorem exists_initialC
    [Module.Finite ℝ E]
    [CompactSpace M]
    (g gRef : SmoothRiemannianMetric I M) :
    ∃ initialC : Nat → Real, (∀ r : Nat, 0 ≤ initialC r) ∧
      ∀ r : Nat, ∀ x : M,
        metricCovDerivNorm (I := I) r g gRef x ≤ initialC r := by
  have hb : ∀ r : Nat, ∃ C : Real, ∀ x : M,
      metricCovDerivNorm (I := I) r g gRef x ≤ C := by
    intro r
    obtain ⟨C, hC⟩ := metricCovDerivNorm_bddOn (I := I) isCompact_univ r g gRef
    exact ⟨C, fun x => hC x (Set.mem_univ x)⟩
  choose C hC using hb
  refine ⟨fun r => max (C r) 0, fun r => le_max_right _ _, ?_⟩
  intro r x
  exact le_trans (hC r x) (le_max_left _ _)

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
        (_hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
        (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
        (_hBprev : ∀ r : Nat, 1 ≤ r → r < N →
          MetricCovDerivOrderBoundOnWindow (I := I) U β ψ gSeq gRef r (Cg r))
        (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
        (_ht0 : t0 ∈ Set.Icc β ψ)
        (_hevComp : ∀ i : Nat, ∀ x ∈ K, ∀ s ∈ Set.Icc β ψ,
          ∀ v : Fin (N + 2) → TangentSpace I x,
            HasDerivAt
              (fun r : Real => metricCovDeriv (I := I) (gSeq i r) gRef N x v)
              (((-2 : Real) • nablaRicReal (I := I) gSeq gRef N i s x) v) s)
        (_hinit : ∀ i : Nat, ∀ x : M, x ∈ K →
          metricCovDerivNorm (I := I) N (gSeq i t0) gRef x ≤ initialC)
        (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
        MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef N Cw := by
  exact cov_order_stage_bound (I := I) hKc hU hKU N hN Bmax hBmax1 Cg KShi hKShi0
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
          (_hequiv : MetricUniformEquivalentOnWindow (I := I) U β ψ gRef gSeq B)
          (_hBmax : ∀ t ∈ Set.Icc β ψ, B t ≤ Bmax)
          (_hShi : MovingShiBoundOn (I := I) U β ψ gSeq N KShi)
          (_ht0 : t0 ∈ Set.Icc β ψ)
          (_hev : ∀ q : Nat, 1 ≤ q → q ≤ N →
            ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc β ψ,
              ∀ v : Fin (q + 2) → TangentSpace I x,
                HasDerivAt
                  (fun r' : Real => metricCovDeriv (I := I) (gSeq i r') gRef q x v)
                  (((-2 : Real) • nablaRicReal (I := I) gSeq gRef q i s x) v) s)
          (_hinit : ∀ q : Nat, 1 ≤ q → q ≤ N →
            ∀ i : Nat, ∀ x ∈ U,
              metricCovDerivNorm (I := I) q (gSeq i t0) gRef x ≤ initialC q)
          (_htime : ∀ t : Real, t ∈ Set.Icc β ψ → |t - t0| ≤ timeRadius),
          MetricCovDerivOrderBoundOnWindow (I := I) K β ψ gSeq gRef r Cw := by
  exact cov_order_tower_bound (I := I) hKc hU hKU N Bmax hBmax1 KShi hKShi0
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
      MetricUniformEquivalentOnWindow (I := I) U t0 ψ gRef gSeq B)
    (hBmax : ∀ t ∈ Set.Ico t0 omega, B t ≤ Bmax)
    (hShi : ∀ ψ ∈ Set.Ico t0 omega,
      MovingShiBoundOn (I := I) U t0 ψ gSeq N KShi)
    (hev : ∀ ψ ∈ Set.Ico t0 omega, ∀ q : Nat, 1 ≤ q → q ≤ N →
      ∀ i : Nat, ∀ x ∈ U, ∀ s ∈ Set.Icc t0 ψ,
        ∀ v : Fin (q + 2) → TangentSpace I x,
          HasDerivAt
            (fun r' : Real => metricCovDeriv (I := I) (gSeq i r') gRef q x v)
            (((-2 : Real) • nablaRicReal (I := I) gSeq gRef q i s x) v) s)
    (hinit : ∀ q : Nat, 1 ≤ q → q ≤ N →
      ∀ i : Nat, ∀ x ∈ U,
        metricCovDerivNorm (I := I) q (gSeq i t0) gRef x ≤ initialC q)
    (htime : ∀ t ∈ Set.Ico t0 omega, |t - t0| ≤ timeRadius) :
    ∀ r : Nat, 1 ≤ r → r ≤ N →
      ∃ Cw : Real, ∀ i : Nat, ∀ s ∈ Set.Ico t0 omega,
        MetricCovDerivOrderBoundOn (I := I) K r (gSeq i s) gRef Cw := by
  intro r h1 hrN
  obtain ⟨Cw, hCw⟩ := cov_order_tower_bound (I := I) hKc hU hKU N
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

end CheegerGromovCompactness
end DifferentialGeometry
