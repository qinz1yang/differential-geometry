module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction

public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Metric
namespace Perturbation

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem endoCovariantDerivative_metricComparisonDifferenceEndomorphism_resolvent
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (V W Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    g₁.inner x
        (((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) x (V x)) (W x)) (Z x) =
      - metricDiffCovDeriv (I := I) g₁ g₀
          (fun y : M => V y)
          (fun y : M => metricComparisonEndomorphism (I := I) g₀ g₁ y (W y))
          (fun y : M => Z y) x := by
  classical
  have hg1gir : ∀ u : TangentSpace I x,
      g₁.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x (W x)) u = g₀.inner x (W x) u := by
    intro u
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner, cotangentToDualLinear_apply,
      cotangentToDual_g0FlatCLM]
  have hpair : g₁.inner x
        (((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) x (V x)) (W x)) (Z x) =
      - g₁.inner x (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (metricComparisonEndomorphism (I := I) g₀ g₁ x (W x)) (V x)) (Z x)
        - g₀.inner x (W x) (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x)) := by
    rw [Analysis.Integration.L2.Tensor.endoCov_gInvDiffRaisedField_fibrewise (I := I) g₀ g₁ x (V x) (W x)]
    rw [map_add, add_apply, map_neg, neg_apply,
      inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]
    simp only [ContinuousLinearMap.coe_coe, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    rw [show (cotangentToCLM (I := I) (ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (W x)))
            (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x)) =
          g₀.inner x (W x) (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x)) from
      cotangentToDual_g0FlatCLM (I := I) g₀ x (W x)
        (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x))]
    ring
  have hk1 := connectionDifference_koszul_metricDiff (I := I) g₁ g₀
    (X := fun y : M => V y) (Y := fun y : M => metricComparisonEndomorphism (I := I) g₀ g₁ y (W y))
    (Z := fun y : M => Z y) V.mdifferentiableAt
    ((Analysis.Integration.L2.Tensor.metricComparisonEndomorphism_section_contMDiff (I := I) g₀ g₁ W x).mdifferentiableAt (by norm_num))
    Z.mdifferentiableAt
  have hk2 := connectionDifference_koszul_metricDiff (I := I) g₁ g₀
    (X := fun y : M => V y) (Y := fun y : M => Z y)
    (Z := fun y : M => metricComparisonEndomorphism (I := I) g₀ g₁ y (W y)) V.mdifferentiableAt
    Z.mdifferentiableAt
    ((Analysis.Integration.L2.Tensor.metricComparisonEndomorphism_section_contMDiff (I := I) g₀ g₁ W x).mdifferentiableAt (by norm_num))
  have hsym := metricDiffCovDeriv_symm_right (I := I) g₁ g₀
    (fun y : M => V y) (fun y : M => Z y)
    (fun y : M => metricComparisonEndomorphism (I := I) g₀ g₁ y (W y)) x
  have hconv : g₀.inner x (W x) (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x)) =
      g₁.inner x (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x))
        (metricComparisonEndomorphism (I := I) g₀ g₁ x (W x)) := by
    rw [← hg1gir (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x)),
      g₁.symm x (metricComparisonEndomorphism (I := I) g₀ g₁ x (W x))
        (Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Z x) (V x))]
  rw [hpair, hconv]
  linarith [hk1, hk2, hsym]

end Perturbation
end Metric
end Geometry
end DifferentialGeometry

end
