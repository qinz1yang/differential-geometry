module

public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Tower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.SuccPred.Nat
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem iterCov_one_eq
    (g₁ g₂ : SmoothRiemannianMetric I M) (r : ℕ)
    (T : TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) r) :
    iterCov (I := I) g₁ r T 1 =
      iterCov (I := I) g₂ r T 1 + diffStep (I := I) g₁ g₂ r T := by
  rw [iterCov_telescoping (I := I) g₁ g₂ r T 1]
  congr 1
  change telescAccum (I := I) g₁ g₂ r T 1 = diffStep (I := I) g₁ g₂ r T
  simp only [telescAccum]
  rw [covStep_zero, zero_add]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem metric_self_norm
    (g : SmoothRiemannianMetric I M) (x : M) :
    TensorInner.FiberMetric.normSq0S (I := I) g x 2 (metricTensorField (I := I) g x) =
      (Module.finrank ℝ E : ℝ) := by
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) := by
    have h' := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
    intro a b
    simpa [TensorInner.Tensor0S.Coordinates.identityInvMetric, TensorInner.Tensor0S.Coordinates.diagonalInvMetric] using h' a b
  have hcard := normSq0S_metricTensor0S_eq_card (I := I) g basis
    (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) hinv
  rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl] at hcard
  rw [show metricTensorField (I := I) g x = metricTensor0S (I := I) g x from by
    apply TensorField.tensor0SSpace_ext (I := I) 2 x
    intro v
    rw [metricTensorField_apply, metricTensor0S_apply]]
  simpa only [Fintype.card_fin] using hcard

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metric_self_sum
    (g : SmoothRiemannianMetric I M) (x : M) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x (2 + k)
          (iterCov (I := I) g 2 (metricTensorField (I := I) g) k x)) =
      Real.sqrt (Module.finrank ℝ E : ℝ) := by
  classical
  rw [Finset.sum_eq_single 0]
  · change Real.sqrt
        (TensorInner.FiberMetric.normSq0S (I := I) g x 2 (metricTensorField (I := I) g x)) =
      Real.sqrt (Module.finrank ℝ E : ℝ)
    rw [metric_self_norm (I := I) g x]
  · intro k hk hk0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [iterCov_metric_zero (I := I) g a]
    exact sqrt_normSq0S_zero (I := I) g x _
  · simp

noncomputable def revJetOneC (Λ : ℝ) : ℝ :=
  2 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) *
    ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * Λ)) *
    (Real.sqrt (Λ ^ 2) * Real.sqrt (Module.finrank ℝ E : ℝ))

noncomputable def revJetTwoC (Λ : ℝ) : ℝ :=
  let L₁ := max (revJetOneC (E := E) Λ) Λ
  let D := Dtower (Module.finrank ℝ E)
    ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * L₁)) 2
    (fun m => if m = 1 then
      (2 : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (2 + 2)) *
        (3 / 2 * Λ ^ 4 * (Λ + Λ * L₁ ^ 2) +
          (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * L₁))
    else 0) 2
  max 0 (Real.sqrt (Λ ^ 4) *
    (D * Real.sqrt (Module.finrank ℝ E : ℝ)))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [CompactSpace M] [I.Boundaryless] in
theorem reverseJetOne
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ) :
    MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀
      (revJetOneC (E := E) Λ) := by
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hEq.1
  intro x _
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₀ x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₀ x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
  rw [DerivativeNorm.metricCovDerivNorm_eq_iterCov (I := I) gBase g₀ 1 basis hinv]
  have htel := iterCov_one_eq (I := I) gBase g₀ 2
    (metricTensorField (I := I) gBase)
  have hself := iterCov_metric_zero (I := I) gBase 0
  rw [hself] at htel
  have hfield :
      iterCov (I := I) g₀ 2 (metricTensorField (I := I) gBase) 1 =
        -diffStep (I := I) gBase g₀ 2
          (metricTensorField (I := I) gBase) :=
    eq_neg_of_add_eq_zero_left htel.symm
  have hneg :
      iterCov (I := I) g₀ 2 (metricTensorField (I := I) gBase) 1 x =
        -(diffStep (I := I) gBase g₀ 2 (metricTensorField (I := I) gBase) x) := by
    exact congrArg (fun S => S x) hfield
  rw [hneg, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg]
  have hstep := diffStep_jet_one_le (I := I) gBase g₀ 2
    (metricTensorField (I := I) gBase) hEq hjet1 (Set.mem_univ x)
  have hmetric := Convergence.sqrt_normSq0S_comp (I := I) hEq (Set.mem_univ x) 2
    (metricTensorField (I := I) gBase x)
  rw [metric_self_norm (I := I) gBase x] at hmetric
  refine hstep.trans ?_
  dsimp [revJetOneC]
  exact mul_le_mul_of_nonneg_left hmetric (by positivity)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem reverseJetTwo
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀
      (revJetTwoC (E := E) Λ) := by
  let C₁ : ℝ := revJetOneC (E := E) Λ
  have hrev1 := reverseJetOne (I := I) gBase g₀ hEq hjet1
  let L₁ : ℝ := max C₁ Λ
  have hrev1' :
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ L₁ :=
    fun x hx => (hrev1 x hx).trans (le_max_left _ _)
  have hfwd1' :
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase L₁ :=
    fun x hx => (hjet1 x hx).trans (le_max_right _ _)
  let D : ℝ :=
    Dtower (Module.finrank ℝ E)
      ((3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * L₁)) 2
      (fun m => if m = 1 then
        (2 : ℝ) * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (2 + 2)) *
          (3 / 2 * Λ ^ 4 * (Λ + Λ * L₁ ^ 2) +
            (3 / 2 : ℝ) * (Real.sqrt (Λ ^ 3) * L₁))
        else 0) 2
  intro x _
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₀ x
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₀ x basis
      (TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g₀ basis hON
  rw [DerivativeNorm.metricCovDerivNorm_eq_iterCov (I := I) gBase g₀ 2 basis hinv]
  have hcomp := Convergence.sqrt_normSq0S_comp (I := I) hEq (Set.mem_univ x) 4
    (iterCov (I := I) g₀ 2 (metricTensorField (I := I) gBase) 2 x)
  have htwo := sqrt_normSq_iterCov_two_le_of_metricUniformEquivalent (I := I) g₀ gBase 2
    (metricTensorField (I := I) gBase) x
    (metricUniformEquivalentOn_symm (I := I) hEq)
    hrev1' hfwd1' hjet2 (Set.mem_univ x)
  rw [metric_self_sum (I := I) gBase x 2] at htwo
  have htwo' :
      Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) gBase x 4
        (iterCov (I := I) g₀ 2 (metricTensorField (I := I) gBase) 2 x)) ≤
        D * Real.sqrt (Module.finrank ℝ E : ℝ) := by
    simpa [D, L₁] using htwo
  refine hcomp.trans ((mul_le_mul_of_nonneg_left htwo'
    (Real.sqrt_nonneg _)).trans ?_)
  exact le_max_right _ _

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem reverseJetPack
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ)
    (hjet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g₀ gBase Λ) :
    let L₁ := max (revJetOneC (E := E) Λ) Λ
    let L₂ := revJetTwoC (E := E) Λ
    0 ≤ L₁ ∧ 0 ≤ L₂ ∧
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase L₁ ∧
      MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ L₁ ∧
      MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀ L₂ := by
  dsimp only
  have hrev1 := reverseJetOne (I := I) gBase g₀ hEq hjet1
  have hrev2 := reverseJetTwo (I := I) gBase g₀ hEq hjet1 hjet2
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hEq.1
  have hL₁ : 0 ≤ max (revJetOneC (E := E) Λ) Λ :=
    hΛ0.trans (le_max_right _ _)
  have hL₂ : 0 ≤ revJetTwoC (E := E) Λ := by
    dsimp [revJetTwoC]
    exact le_max_left _ _
  refine ⟨hL₁, hL₂, ?_, ?_, hrev2⟩
  · intro x hx
    exact (hjet1 x hx).trans (le_max_right _ _)
  · intro x hx
    exact (hrev1 x hx).trans (le_max_left _ _)


end DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
