module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.ParallelRaise
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.RoughLaplacianCometricTrace
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply riemannianFiberNormSq_eq_sum_componentRS_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private lemma real_le_sq_of_sqrt_le {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r)
    (h : Real.sqrt y ≤ r) : y ≤ r ^ 2 := by
  nlinarith [Real.sqrt_nonneg y, Real.sq_sqrt hy, h, hr]

private lemma real_split_pair_bound {S AB A B C : ℝ}
    (h1 : S ≤ 2 * AB + 2 * C) (h2 : AB ≤ 2 * A + 2 * B)
    (hA : A = C) (hB : B = C) : S ≤ 4 * C + 4 * C + 2 * C := by
  rw [hA, hB] at h2
  linarith

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma cometricLmodel_covectorOfCLM_inner_local (g₁ : SmoothRiemannianMetric I M) (y : M)
    (φ : E →L[ℝ] ℝ) (u : TangentSpace I y) :
    g₁.inner y ((tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
      (cometricLmodel (I := I) g₁ y
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ))) u =
      φ (tangentSpaceModelContinuousLinearEquiv (I := I) y u) := by
  have h1 : (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm
        (cometricLmodel (I := I) g₁ y
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)) =
      inverseMetricSharpFib (I := I) g₁ y
        ((DifferentialGeometry.Geometry.TensorField.tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) 1 y).symm
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)) := rfl
  rw [h1, inverseMetricSharpFib_inner (I := I) g₁ y _ u, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
  change (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)
      (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) y u) =
    φ (tangentSpaceModelContinuousLinearEquiv (I := I) y u)
  rw [DifferentialGeometry.Geometry.TensorField.Algebra.model_covectorOfCLM_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem cometricLmodel_sub_eq_metricComparisonDifferenceEndomorphism
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (φ : E →L[ℝ] ℝ) :
    cometricLmodel (I := I) g₁ x (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)
        - cometricLmodel (I := I) g₀ x (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (cometricLmodel (I := I) g₀ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)))) := by
  set α : Tensor0SSpace 1 I x :=
    DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ with hα
  set w₀ : TangentSpace I x := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
    (cometricLmodel (I := I) g₀ x α) with hw₀
  set w₁ : TangentSpace I x := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
    (cometricLmodel (I := I) g₁ x α) with hw₁
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.injective
  simp only [map_sub, ContinuousLinearEquiv.symm_apply_apply]
  apply DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.eq_of_inner_eq (I := I) g₁
  intro u
  have hLHS : g₁.inner x (w₁ - w₀) u = g₁.inner x w₁ u - g₁.inner x w₀ u := by
    rw [map_sub (g₁.inner x), sub_apply]
  have hg1w1 : g₁.inner x w₁ u =
      φ (tangentSpaceModelContinuousLinearEquiv (I := I) x u) := by
    rw [hw₁, hα]
    exact cometricLmodel_covectorOfCLM_inner_local (I := I) g₁ x φ u
  have hg0w0 : g₀.inner x w₀ u =
      φ (tangentSpaceModelContinuousLinearEquiv (I := I) x u) := by
    rw [hw₀, hα]
    exact cometricLmodel_covectorOfCLM_inner_local (I := I) g₀ x φ u
  have hRHS : g₁.inner x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x w₀) u
      = g₀.inner x w₀ u - g₁.inner x w₀ u :=
    DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x w₀ u
  rw [hLHS, hRHS, hg1w1, hg0w0]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricDoubleTraceCoefficient_operatorFieldApplication_sub_eq_gInvDiffContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) W) x v
      - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀) W) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  classical
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian (I := I) (M := M) g₀ g₁ W x v,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian (I := I) (M := M) g₀ g₀ W x v]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  set rest : Fin 3 → E := Fin.cons ((Module.finBasis ℝ E) k) v with hrest
  set f : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ :=
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 W x with hf
  have hcons : ∀ z : E,
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
        (Fin.cons z (Fin.cons ((Module.finBasis ℝ E) k) v)) =
          f (Fin.cons z rest) := fun z => rfl
  have hslot0 : ∀ a b : E,
      f (Fin.cons a rest) - f (Fin.cons b rest) = f (Fin.cons (a - b) rest) := by
    intro a b
    have hcurry : ∀ z : E,
        f (Fin.cons z rest)
          = ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 4 => E) ℝ) f
              z) rest := by
      intro z; rw [continuousMultilinearCurryLeftEquiv_apply]
    rw [hcurry a, hcurry b, hcurry (a - b)]
    rw [map_sub, sub_apply]
  have hkey : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
        (Fin.cons (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v))
        - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons (cometricLmodel (I := I) g₀ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v))
      = Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
    rw [hcons (cometricLmodel (I := I) g₁ x _), hcons (cometricLmodel (I := I) g₀ x _),
      hcons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm _))), hslot0]
    rw [cometricLmodel_sub_eq_metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
      ((Module.finBasis ℝ E).cDualBasis k)]
  exact hkey

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem connLapCometric_g1_sub_g0_eq_gInvDiffContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v
      - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  have hg₀ : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      Tensor.CovGrad.Metric.rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace (I := I) g₀ S x
        (fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j))
  rw [hg₀]
  exact cometricDoubleTraceCoefficient_operatorFieldApplication_sub_eq_gInvDiffContraction (I := I) (M := M) g₀ g₁
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x v

def deTurckPrincipalCometricCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 :=
  Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁
    - Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀

def deTurckPrincipalCometricTerm (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 2 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
    (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma unitModel_operatorFieldApplication_sub_distrib
    (g₀ : SmoothRiemannianMetric I M) (Φ₁ Φ₂ : SmoothCcTensor g₀ 4 2)
    (W : SmoothCcTensor g₀ 0 4) (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 (Φ₁ - Φ₂) W) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₁ W) x v
        - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂ W) x
          v := by
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_sub_left (I := I) (M := M) g₀ 4 2]
  simp only [Tensor.CovGrad.UnitModel.unitModel]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, Tensor0SSpace.toModel_sub, sub_apply]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem deTurckPrincipalCometricTerm_unitModel_eq_gInvDiffContraction
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ S) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  classical
  rw [deTurckPrincipalCometricTerm, deTurckPrincipalCometricCoeff,
    unitModel_operatorFieldApplication_sub_distrib (I := I) (M := M) g₀
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁)
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x v]
  have hg0 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v
      = Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x v :=
    (by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (Tensor.CovGrad.Metric.rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace (I := I) g₀ S x
          (fun j => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v j))).symm)
  rw [hg0]
  exact connLapCometric_g1_sub_g0_eq_gInvDiffContraction (I := I) (M := M) g₀ g₁ S x v

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckPrincipalCometricCoeff_eq_cometricDoubleTrace_sub (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) =
      cometricDoubleTraceFib (I := I) g₁ 2 x - cometricDoubleTraceFib (I := I) g₀ 2 x := by
  rw [deTurckPrincipalCometricCoeff, SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient_toSection (I := I) (M := M) g₀ g₁,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient_toSection (I := I) (M := M) g₀ g₀]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckPrincipalCometricCoeff_toModel_eq (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (w : Tensor0SSpace 4 I x) (m : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) w) m =
      ∑ k : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel w)
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₀ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))))))
            (Fin.cons (((Module.finBasis ℝ E) k : E)) m)) := by
  classical
  rw [deTurckPrincipalCometricCoeff_eq_cometricDoubleTrace_sub (I := I) (M := M) g₀ g₁ x,
    sub_apply, Tensor0SSpace.toModel_sub,
    sub_apply,
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
    DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply, DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  set wm : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ := Tensor0SSpace.toModel w with hwm
  set tail : Fin 3 → E := Fin.cons (((Module.finBasis ℝ E) k : E)) m with htail
  have hcurry : ∀ z : E,
      wm (Fin.cons z tail)
        = ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 4 => E) ℝ) wm
            z) tail := by
    intro z; rw [continuousMultilinearCurryLeftEquiv_apply]
  rw [hcurry (cometricLmodel (I := I) g₁ x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))),
    hcurry (cometricLmodel (I := I) g₀ x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))),
    hcurry (tangentSpaceModelContinuousLinearEquiv (I := I) x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (cometricLmodel (I := I) g₀ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))))))]
  rw [← sub_apply, ← map_sub]
  rw [cometricLmodel_sub_eq_metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x
    ((Module.finBasis ℝ E).cDualBasis k)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
        (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine ContinuousLinearMap.ext (fun w => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [deTurckPrincipalCometricCoeff_toModel_eq (I := I) (M := M) g₀ g₁ x w m,
    DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection,
    ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_toSection,
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel, DifferentialGeometry.Geometry.Metric.Contraction.modelDoubleTrace_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection,
    slotInsertEndoFib_apply_eval, Fin.cons_zero, Fin.update_cons_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma cometricLmodel_flatCovector_eq (g₀ : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    cometricLmodel (I := I) g₀ x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((g₀.inner x v).comp
            (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x v := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.eq_of_inner_eq (I := I) g₀
  intro u
  rw [cometricLmodel_covectorOfCLM_inner_local (I := I) g₀ x
    ((g₀.inner x v).comp
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap) u,
    ContinuousLinearMap.comp_apply]
  exact congrArg (g₀.inner x v)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma sum_inner_smul_cometricLmodel_finBasis_eq (g₀ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (b : Fin n) :
    ∑ k : Fin (Module.finrank ℝ E),
        (g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k)) : ℝ) •
          cometricLmodel (I := I) g₀ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (e b) := by
  classical
  have hsmul : ∀ k : Fin (Module.finrank ℝ E),
      (g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        ((Module.finBasis ℝ E) k)) : ℝ) •
          cometricLmodel (I := I) g₀ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))
        = cometricLmodel (I := I) g₀ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k)) : ℝ) •
                ((Module.finBasis ℝ E).cDualBasis k))) := by
    intro k
    rw [map_smul, map_smul]
  rw [Finset.sum_congr rfl (fun k _ => hsmul k)]
  rw [← map_sum, ← map_sum]
  have hcoe : ∀ k : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis k)
        = LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k) := by
    intro k
    rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
    congr 1
    exact congrFun (Module.Basis.coe_dualBasis (Module.finBasis ℝ E)) k
  have hsum : (∑ k : Fin (Module.finrank ℝ E),
        (g₀.inner x (e b) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k)) : ℝ) •
          ((Module.finBasis ℝ E).cDualBasis k))
      = (g₀.inner x (e b)).comp
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap := by
    have hrepr := cdual_sum_repr (Module.finBasis ℝ E)
      ((g₀.inner x (e b)).comp
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap)
    refine Eq.trans ?_ hrepr
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hcoe k]
    congr 1
  rw [hsum]
  exact cometricLmodel_flatCovector_eq (I := I) g₀ x (e b)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma deTurckPrincipalCometricCoeff_component_eq (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K : Fin 4 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) n e K J =
      g₀.inner x (e (K 0)) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x (e (K 1))) *
        ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0)) := by
  classical
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x)
          (coframeS (I := I) (M := M) g₀ x 4 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := rfl
  rw [hcomp, deTurckPrincipalCometricCoeff_toModel_eq (I := I) (M := M) g₀ g₁ x
    (coframeS (I := I) (M := M) g₀ x 4 e K)
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))]
  set Rk : Fin (Module.finrank ℝ E) → TangentSpace I x := fun k =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      (cometricLmodel (I := I) g₀ x
        (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))) with hRk
  set Λ : TangentSpace I x →L[ℝ] TangentSpace I x :=
    DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x with hΛ
  have hk : ∀ k : Fin (Module.finrank ℝ E),
      (Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 4 e K))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Λ (Rk k)))
            (Fin.cons (((Module.finBasis ℝ E) k : E))
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J j)))))
        = g₀.inner x (e (K 0)) (Λ (Rk k))
          * g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k))
          * ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0)) := by
    intro k
    have hcf : (Tensor0SSpace.toModel (coframeS (I := I) (M := M) g₀ x 4 e K))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Λ (Rk k)))
            (Fin.cons (((Module.finBasis ℝ E) k : E))
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J j)))))
        = coframeS (I := I) (M := M) g₀ x 4 e K
            (Fin.cons ((Λ (Rk k)) : TangentSpace I x)
              (Fin.cons ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k))
                (fun j => (e (J j) : TangentSpace I x)))) := rfl
    rw [hcf, coframeS_apply, Fin.prod_univ_four]
    change g₀.inner x (e (K 0)) (Λ (Rk k))
          * g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k))
          * g₀.inner x (e (K 2)) (e (J 0))
          * g₀.inner x (e (K 3)) (e (J 1))
        = _
    rw [horth (K 2) (J 0), horth (K 3) (J 1)]
    ring
  rw [Finset.sum_congr rfl (fun k _ => hk k)]
  rw [← Finset.sum_mul]
  congr 1
  have hpull : g₀.inner x (e (K 0)) (Λ
          (∑ k : Fin (Module.finrank ℝ E),
            (g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) : ℝ) • Rk k))
      = ∑ k : Fin (Module.finrank ℝ E),
          g₀.inner x (e (K 0)) (Λ (Rk k)) *
            g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have hflat : (∑ k : Fin (Module.finrank ℝ E),
        (g₀.inner x (e (K 1)) ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          ((Module.finBasis ℝ E) k)) : ℝ) • Rk k) = e (K 1) := by
    apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
    rw [map_sum]
    refine (Finset.sum_congr rfl (fun k _ => ?_)).trans
      (sum_inner_smul_cometricLmodel_finBasis_eq (I := I) g₀ x e (K 1))
    rw [map_smul, hRk, ContinuousLinearEquiv.apply_symm_apply]
  rw [← hpull, hflat]

lemma sum_pi_fin_succ {n : ℕ} {β : Type*} [AddCommMonoid β]
    {N : ℕ} (g : (Fin (N + 1) → Fin n) → β) :
    (∑ p : Fin (N + 1) → Fin n, g p)
      = ∑ a : Fin n, ∑ q : Fin N → Fin n, g (Fin.cons a q) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Fin n)).sum_comp g]
  rw [Fintype.sum_prod_type]
  rfl

lemma sum_sq_mul_delta_eq_card_sq_mul_sum_sq (n : ℕ) (f : Fin n → Fin n → ℝ) :
    (∑ K : Fin 4 → Fin n, ∑ J : Fin 2 → Fin n,
      (f (K 0) (K 1) *
        ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2)
      = (n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (f a b) ^ 2 := by
  classical
  have hJcollapse : ∀ K : Fin 4 → Fin n,
      (∑ J : Fin 2 → Fin n,
        (f (K 0) (K 1) *
          ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2)
        = (f (K 0) (K 1)) ^ 2 := by
    intro K
    have hsplit : ∀ J : Fin 2 → Fin n,
        (f (K 0) (K 1) *
          ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2
          = (f (K 0) (K 1)) ^ 2 *
              ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0)) := by
      intro J
      by_cases h2 : K 2 = J 0 <;> by_cases h3 : K 3 = J 1 <;>
        simp [h2, h3]
    rw [Finset.sum_congr rfl (fun J _ => hsplit J), ← Finset.mul_sum]
    rw [sum_pi_fin_succ (fun J : Fin 2 → Fin n =>
      (if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))]
    have hinner : ∀ a : Fin n, (∑ q : Fin 1 → Fin n,
        (if K 2 = (Fin.cons a q : Fin 2 → Fin n) 0 then (1 : ℝ) else 0) *
          (if K 3 = (Fin.cons a q : Fin 2 → Fin n) 1 then (1 : ℝ) else 0))
        = (if K 2 = a then (1 : ℝ) else 0) := by
      intro a
      rw [sum_pi_fin_succ (fun q : Fin 1 → Fin n =>
        (if K 2 = (Fin.cons a q : Fin 2 → Fin n) 0 then (1 : ℝ) else 0) *
          (if K 3 = (Fin.cons a q : Fin 2 → Fin n) 1 then (1 : ℝ) else 0))]
      have hb : ∀ b : Fin n, (∑ _r : Fin 0 → Fin n,
          (if K 2 = (Fin.cons a (Fin.cons b (_r : Fin 0 → Fin n)) : Fin 2 → Fin n) 0
            then (1 : ℝ) else 0) *
            (if K 3 = (Fin.cons a (Fin.cons b (_r : Fin 0 → Fin n)) : Fin 2 → Fin n) 1
              then (1 : ℝ) else 0))
          = (if K 2 = a then (1 : ℝ) else 0) * (if K 3 = b then (1 : ℝ) else 0) := by
        intro b
        have hbody : ∀ r : Fin 0 → Fin n,
            (if K 2 = (Fin.cons a (Fin.cons b r) : Fin 2 → Fin n) 0 then (1 : ℝ) else 0) *
              (if K 3 = (Fin.cons a (Fin.cons b r) : Fin 2 → Fin n) 1 then (1 : ℝ) else 0)
            = (if K 2 = a then (1 : ℝ) else 0) * (if K 3 = b then (1 : ℝ) else 0) := by
          intro r
          rw [show (Fin.cons a (Fin.cons b r) : Fin 2 → Fin n) 0 = a from rfl,
            show (Fin.cons a (Fin.cons b r) : Fin 2 → Fin n) 1 = b from rfl]
        rw [Finset.sum_congr rfl (fun r _ => hbody r), Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_fin, pow_zero, one_smul]
      rw [Finset.sum_congr rfl (fun b _ => hb b), ← Finset.mul_sum]
      rw [Finset.sum_ite_eq Finset.univ (K 3) (fun _ => (1 : ℝ))]
      simp
    rw [Finset.sum_congr rfl (fun a _ => hinner a)]
    rw [Finset.sum_ite_eq Finset.univ (K 2) (fun _ => (1 : ℝ))]
    simp
  rw [Finset.sum_congr rfl (fun K _ => hJcollapse K)]
  rw [sum_pi_fin_succ (fun K : Fin 4 → Fin n => (f (K 0) (K 1)) ^ 2)]
  have hstep : ∀ a : Fin n, (∑ q : Fin 3 → Fin n,
      (f ((Fin.cons a q : Fin 4 → Fin n) 0) ((Fin.cons a q : Fin 4 → Fin n) 1)) ^ 2)
      = (n : ℝ) ^ 2 * ∑ b : Fin n, (f a b) ^ 2 := by
    intro a
    rw [sum_pi_fin_succ (fun q : Fin 3 → Fin n =>
      (f ((Fin.cons a q : Fin 4 → Fin n) 0) ((Fin.cons a q : Fin 4 → Fin n) 1)) ^ 2)]
    have hb : ∀ b : Fin n, (∑ r : Fin 2 → Fin n,
        (f ((Fin.cons a (Fin.cons b r) : Fin 4 → Fin n) 0)
          ((Fin.cons a (Fin.cons b r) : Fin 4 → Fin n) 1)) ^ 2)
        = (n : ℝ) ^ 2 * (f a b) ^ 2 := by
      intro b
      have hval : ∀ r : Fin 2 → Fin n,
          (f ((Fin.cons a (Fin.cons b r) : Fin 4 → Fin n) 0)
            ((Fin.cons a (Fin.cons b r) : Fin 4 → Fin n) 1)) ^ 2 = (f a b) ^ 2 := by
        intro r
        rw [show (Fin.cons a (Fin.cons b r) : Fin 4 → Fin n) 0 = a from rfl,
          show (Fin.cons a (Fin.cons b r) : Fin 4 → Fin n) 1 = b from rfl]
      rw [Finset.sum_congr rfl (fun r _ => hval r), Finset.sum_const, Finset.card_univ]
      simp only [Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun b _ => hb b), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a _ => hstep a), ← Finset.mul_sum]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_deTurckPrincipalCometricCoeff_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) g₀ h δ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δ / (1 - δ)) ^ 2 := by
  classical
  set Λ : TangentSpace I x →L[ℝ] TangentSpace I x :=
    DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g₀ g₁ x with hΛ
  obtain ⟨n, e, hn, horth, hpar, hrepr⟩ :=
    CurvatureOperator.Bounds.CovariantTwoTensor.exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
  have hnE : (n : ℝ) = (Module.finrank ℝ E : ℝ) := by rw [hn]; rfl
  rw [riemannianFiberNormSq_eq_sum_componentRS_sq (I := I) (M := M) g₀ x 4 2 e hrepr
    (show TensorRSSpace 4 2 I x from
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x)]
  have hcompsq : ∀ (K : Fin 4 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x) n e K J) ^ 2
        = (g₀.inner x (e (K 0)) (Λ (e (K 1))) *
            ((if K 2 = J 0 then (1 : ℝ) else 0) * (if K 3 = J 1 then (1 : ℝ) else 0))) ^ 2 := by
    intro K J
    rw [deTurckPrincipalCometricCoeff_component_eq (I := I) g₀ g₁ x e horth K J, hΛ]
  rw [Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => hcompsq K J))]
  rw [sum_sq_mul_delta_eq_card_sq_mul_sum_sq n (fun a b => g₀.inner x (e a) (Λ (e b)))]
  have hr_nn : (0 : ℝ) ≤ δ / (1 - δ) := div_nonneg hδ_nn (by linarith)
  set r : ℝ := δ / (1 - δ) with hr
  have hper : ∀ b : Fin n, g₀.inner x (Λ (e b)) (Λ (e b)) ≤ r ^ 2 := by
    intro b
    have hsqrt := DifferentialGeometry.Geometry.Metric.sqrt_inner_metricComparisonDifferenceEndomorphism_le (I := I) g₀ g₁ h htie hδ_lt hδ_nn hδ x (e b)
    rw [← hΛ, ← hr] at hsqrt
    have he1 : g₀.inner x (e b) (e b) = 1 := by rw [horth b b]; simp
    rw [he1, Real.sqrt_one, mul_one] at hsqrt
    have hLnn : 0 ≤ g₀.inner x (Λ (e b)) (Λ (e b)) :=
      DifferentialGeometry.metric_inner_self_nonneg (I := I) (M := M) g₀ x
        (Λ (e b))
    have hsq := Real.sq_sqrt hLnn
    exact real_le_sq_of_sqrt_le hLnn hr_nn hsqrt
  have hParseval : ∀ b : Fin n,
      (∑ a : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2) = g₀.inner x (Λ (e b)) (Λ (e b)) := by
    intro b
    have hpb := hpar (Λ (e b))
    refine hpb ▸ ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [g₀.symm x (e a) (Λ (e b))]
  have hAB : (∑ a : Fin n, ∑ b : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2)
      ≤ (n : ℝ) * r ^ 2 := by
    rw [Finset.sum_comm]
    calc (∑ b : Fin n, ∑ a : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2)
        = ∑ b : Fin n, g₀.inner x (Λ (e b)) (Λ (e b)) :=
          Finset.sum_congr rfl (fun b _ => hParseval b)
      _ ≤ ∑ _b : Fin n, r ^ 2 := Finset.sum_le_sum (fun b _ => hper b)
      _ = (n : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  calc (n : ℝ) ^ 2 * ∑ a : Fin n, ∑ b : Fin n, (g₀.inner x (e a) (Λ (e b))) ^ 2
      ≤ (n : ℝ) ^ 2 * ((n : ℝ) * r ^ 2) := mul_le_mul_of_nonneg_left hAB hn_nn
    _ = (Module.finrank ℝ E : ℝ) ^ 3 * r ^ 2 := by rw [← hnE]; ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem riemannianFiberNormSq_deTurckPrincipalCometricTerm_le
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) g₀ h δ) (S : SmoothCcTensor g₀ 0 2) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ S).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 * (δ / (1 - δ)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x) := by
  have hcomp := OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 0 4 2 x
    (show TensorRSSpace 4 2 I x from
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x)
    (show TensorRSSpace 0 4 I x from
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x)
  have harm_sec : (deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ S).toSection x =
      (show TensorRSSpace 0 2 I x from
        (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁).toSection x).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x)) := by
    rw [deTurckPrincipalCometricTerm,
      OperatorField.Defs.Spectral.operatorFieldApplication_toSection (I := I) (M := M) g₀ 4 2
        (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S) x]
  rw [harm_sec]
  refine hcomp.trans ?_
  have hcoeff := riemannianFiberNormSq_deTurckPrincipalCometricCoeff_le
    (I := I) (M := M) g₀ g₁ h htie hδ_lt hδ_nn hδ x
  have hW_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 4 x _
  exact mul_le_mul_of_nonneg_right hcoeff hW_nn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_smul_local (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma combinedTrace42Model_apply_symbolic
    (L : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciPrincipalCoefficientDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        (modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm D) m
          + modelDoubleTrace (E := E) 2 L
            (ContinuousMultilinearMap.domDomCongr Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm D)
              (fun j : Fin 2 => m ((Equiv.swap (0 : Fin 2) 1) j))
          - modelDoubleTrace (E := E) 2 L D m) := by
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciPrincipalCoefficientDoubleTraceModel, smul_apply,
    smul_apply, smul_eq_mul]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)
        + (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀) =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm
        + DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 2 (Equiv.swap (0 : Fin 2) 1)
              (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)) Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm
        - deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine ContinuousLinearMap.ext (fun w => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, Tensor0SSpace.toModel_add, add_apply]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, Tensor0SSpace.toModel_sub, sub_apply,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient_toSection, Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient_toSection,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficientFiber_toModel, Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficientFiber_toModel,
    combinedTrace42Model_apply_symbolic, combinedTrace42Model_apply_symbolic]
  rw [SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add, ContMDiffSection.coe_sub,
    ContMDiffSection.coe_add, Pi.sub_apply, Pi.add_apply, sub_apply,
    add_apply, Tensor0SSpace.toModel_sub, Tensor0SSpace.toModel_add,
    sub_apply, add_apply]
  simp only [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection,
    toModel_rsDomDomCongr_apply, deTurckPrincipalCometricCoeff_eq_cometricDoubleTrace_sub,
      DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_toModel,
    Tensor0SSpace.toModel_ofModel, Tensor0SSpace.toModel_sub, sub_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma riemannianFiberNormSq_iteratedCovGrad_ricciDeTurckPrincipalCoefficient_sub_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
            - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)).toSection x) ≤
      (10 / 4 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) := by
  classical
  set R3 := deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁ with hR3
  set R1 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 R3 Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm with hR1
  set R2 := DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 4 2 (Equiv.swap (0 : Fin 2) 1) R3)
    Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm with hR2
  set A := Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
    - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀ with hA
  have hid : A + A = R1 + R2 - R3 := by
    rw [hA, hR1, hR2, hR3]
    exact ricciDeTurckPrincipalCoefficient_sub_add_self_eq_reindex_sum
      (I := I) (M := M) g₀ g₁
  have hiter : CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A + CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A =
      CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1 + CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2
        - CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3 := by
    rw [← iteratedCovGrad_add, hid, iteratedCovGrad_sub, iteratedCovGrad_add]
  have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A).toSection x
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A).toSection x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1).toSection x
        + (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2).toSection x
        - (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3).toSection x := by
    have hcg := congrArg (fun T : SmoothCcTensor g₀ 4 (2 + i) =>
      (T.toSection x : TensorRSSpace 4 (2 + i) I x)) hiter
    simpa only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply] using hcg
  set PA0 := (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i A).toSection x with hPA0
  set PA := (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R1).toSection x with hPA
  set PB := (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R2).toSection x with hPB
  set PC := (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i R3).toSection x with hPC
  have hbA : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PA =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    rw [hPA, hPC, hR1]
    exact riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 4 2 R3
      Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm i x
  have hbB : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PB =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    rw [hPB, hPC, hR2]
    exact riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 4 2
      Tensor.CovGrad.RicciDeTurck.SectionDifference.koszulDoubleTraceSlotPerm
      (Equiv.swap (0 : Fin 2) 1) R3 i x
  have hnegC : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x (-PC) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    have hh := riemannianFiberNormSq_smul_local (I := I) (M := M) g₀ 4 (2 + i) x (-1 : ℝ) PC
    rw [neg_one_smul] at hh
    rw [hh]; norm_num
  have hsum : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x (PA + PB - PC) ≤
      4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC
        + 4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC
        + 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    have h1 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + i) x (PA + PB) (-PC)
    have h2 := riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 4 (2 + i) x PA PB
    rw [hnegC] at h1
    rw [show PA + PB - PC = (PA + PB) + (-PC) from sub_eq_add_neg _ _]
    exact real_split_pair_bound h1 h2 hbA hbB
  have hlhs4 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x (PA0 + PA0) =
      4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PA0 := by
    rw [show PA0 + PA0 = (2 : ℝ) • PA0 from (two_smul ℝ PA0).symm,
      riemannianFiberNormSq_smul_local]
    norm_num
  have hkey : 4 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PA0 ≤
      10 * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x PC := by
    rw [← hlhs4, hsec]
    linarith [hsum]
  linarith [hkey, riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (2 + i) x PC]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma slotInsertEndoCc_succ_eq_reindex_slotExtend_local
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1) Λ =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
        (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
          (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (s + 1) (s + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ)))
        (Equiv.swap (0 : Fin (s + 1 + 1)) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 1 + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1) Λ).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace (s + 1 + 1) I x →L[ℝ] Tensor0SSpace (s + 1 + 1) I x from
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
          (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
            (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (s + 1) (s + 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ)))
          (Equiv.swap (0 : Fin (s + 1 + 1)) 1)).toSection x) D) m
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection,
    slotInsertEndoFib_apply_eval]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection,
    toModel_rsDomDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply, OperatorField.Defs.Spectral.slotExtend_toSection]
  rw [show (fun k : Fin (s + 1 + 1) => m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) k)) =
      Fin.cons (m 1) (fun j : Fin (s + 1) =>
        m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ j))) from by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero, Equiv.swap_apply_left]
    · simp only [Fin.cons_succ]]
  rw [OperatorField.Basic.Spectral.slotExtendFib_apply_eval]
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection,
    slotInsertEndoFib_apply_eval, Multilinear.Bundle.tensor0S_curry_toModel_apply,
    Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
  have hswap_succ0 : (Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (0 : Fin (s + 1))) = 0 := by
    rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl, Equiv.swap_apply_right]
  rw [hswap_succ0]
  congr 1
  funext k
  refine Fin.cases ?_ (fun k₁ => ?_) k
  · rw [Equiv.swap_apply_left,
      show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl, Fin.cons_succ,
      Function.update_self, Function.update_self]
  · refine Fin.cases ?_ (fun k₂ => ?_) k₁
    · have h10 : (1 : Fin (s + 1 + 1)) ≠ 0 := by
        rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
        exact Fin.succ_ne_zero _
      rw [show (Fin.succ (0 : Fin (s + 1)) : Fin (s + 1 + 1)) = 1 from rfl,
        Function.update_of_ne h10, Equiv.swap_apply_right, Fin.cons_zero]
    · have hne0 : (Fin.succ (Fin.succ k₂) : Fin (s + 1 + 1)) ≠ 0 := Fin.succ_ne_zero _
      have hne1 : (Fin.succ (Fin.succ k₂) : Fin (s + 1 + 1)) ≠ 1 := by
        rw [show (1 : Fin (s + 1 + 1)) = Fin.succ (0 : Fin (s + 1)) from rfl]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)
      rw [Function.update_of_ne hne0, Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.cons_succ,
        Function.update_of_ne (Fin.succ_ne_zero k₂)]
      change m (Fin.succ (Fin.succ k₂)) =
        m ((Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Fin.succ (Fin.succ k₂)))
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_succ_le
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1 + 1) ((s + 1 + 1) + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 1 + 1) (s + 1 + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1) Λ)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1) ((s + 1) + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 1) (s + 1) i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ)).toSection x) := by
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1 + 1) ((s + 1 + 1) + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 1 + 1) (s + 1 + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1) Λ)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 1 + 1) ((s + 1 + 1) + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 1 + 1) (s + 1 + 1) i
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (s + 1) (s + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ))).toSection x) := by
    rw [slotInsertEndoCc_succ_eq_reindex_slotExtend_local (I := I) (M := M) g₀ s Λ]
    exact riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ (s + 1 + 1) (s + 1 + 1)
      (Equiv.swap (0 : Fin (s + 1 + 1)) 1) (Equiv.swap (0 : Fin (s + 1 + 1)) 1)
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (s + 1) (s + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ)) i x
  rw [hA]
  exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ (s + 1) (s + 1)
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ s Λ) i x

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_succ_succ_le
    (g₀ : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (l : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 Λ)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1 Λ)).toSection x) := by
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have h1 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_succ_le (I := I) (M := M) g₀ 2 Λ l x
  have h2 := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_succ_le (I := I) (M := M) g₀ 1 Λ l x
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 l
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 Λ)).toSection x)
      ≤ (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 (3 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 3 l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 Λ)).toSection x) := h1
    _ ≤ (Module.finrank ℝ E : ℝ) *
          ((Module.finrank ℝ E : ℝ) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1 Λ)).toSection x)) :=
        mul_le_mul_of_nonneg_left h2 hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 1 Λ)).toSection x) := by ring

private lemma real_parallel_diagonal_grid_le
    (f g h : ℕ → ℝ) (i : ℕ) (a K c : ℝ)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hf0 : f 0 ≤ K)
    (hf_succ : ∀ k, f (k + 1) = 0) (hg : ∀ l, 0 ≤ g l)
    (hgh : ∀ l, g l ≤ c * h l) :
    a * (∑ k ∈ Finset.range (i + 1),
      f k * ∑ l ∈ Finset.range (i + 1 - k), g l) ≤
      a * K * c * ∑ l ∈ Finset.range (i + 1), h l := by
  have hgrid : (∑ k ∈ Finset.range (i + 1),
      f k * ∑ l ∈ Finset.range (i + 1 - k), g l) ≤
      K * ∑ l ∈ Finset.range (i + 1), g l := by
    rw [Finset.sum_range_succ']
    simp only [hf_succ, zero_mul, Finset.sum_const_zero, zero_add, Nat.sub_zero]
    exact mul_le_mul_of_nonneg_right hf0 (Finset.sum_nonneg (fun l _ => hg l))
  have hsum : (∑ l ∈ Finset.range (i + 1), g l) ≤
      c * ∑ l ∈ Finset.range (i + 1), h l := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _ => hgh l)
  calc
    a * (∑ k ∈ Finset.range (i + 1),
        f k * ∑ l ∈ Finset.range (i + 1 - k), g l)
      ≤ a * (K * ∑ l ∈ Finset.range (i + 1), g l) :=
        mul_le_mul_of_nonneg_left hgrid ha
    _ ≤ a * (K * (c * ∑ l ∈ Finset.range (i + 1), h l)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK) ha
    _ = a * K * c * ∑ l ∈ Finset.range (i + 1), h l := by
        simp only [mul_assoc]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma riemannianFiberNormSq_iteratedCovGrad_deTurckPrincipalCometricCoeff_le
    (g₀ g₁ : SmoothRiemannianMetric I M) {K : ℝ} (hK_nn : 0 ≤ K)
    (hK_bound : ∀ b : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 b
      ((DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2).toSection b) ≤ K)
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
      diagonalGridGrowthFactor (E := E) i * K * (Module.finrank ℝ E : ℝ) ^ 2 *
        ∑ l ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  classical
  let Φ := DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2
  let S := Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
    (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁)
  let A : ℕ → ℝ := fun k =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + k) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 k Φ).toSection x)
  let B : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 l S).toSection x)
  let T : ℕ → ℝ := fun l =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
        (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x)
  let n : ℝ := Module.finrank ℝ E
  have hcovgrad0 : CovariantGradient.covGrad (I := I) (M := M) g₀ 4 2 Φ = 0 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ 2
  have hA0 : A 0 ≤ K := hK_bound x
  have hA_succ (k : ℕ) : A (k + 1) = 0 := by
    dsimp only [A]
    rw [Tensor.CovGrad.ConnectionDifference.RaisedKoszul.iteratedCovGrad_eq_zero_of_covGrad_eq_zero (I := I) g₀ 4 2 Φ hcovgrad0 k]
    simp only [SmoothCcTensor.toSection_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      riemannianFiberNormSq_zero]
  have hB_nn (l : ℕ) : 0 ≤ B l :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 (4 + l) x _
  have hB_bound (l : ℕ) : B l ≤ n ^ 2 * T l := by
    dsimp only [B, T, S]
    rw [Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc]
    exact riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_succ_succ_le
      (I := I) (M := M) g₀
      (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) l x
  have happ_nn : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := by
    rw [diagonalGridGrowthFactor]; positivity
  rw [deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo
    (I := I) (M := M) g₀ g₁]
  refine (riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ i 4 4 2 Φ S x).trans ?_
  exact real_parallel_diagonal_grid_le A B T i
    (diagonalGridGrowthFactor (E := E) i) K (n ^ 2)
    happ_nn hK_nn hA0 hA_succ hB_nn hB_bound

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem pcc_riemannianFiberNormSq_of_bound
    (g₀ g₁ : SmoothRiemannianMetric I M) {K : ℝ} (hK : 0 ≤ K)
    (hKb : ∀ b : M, riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 b
      ((DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2).toSection b) ≤ K)
    (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
      operatorFieldApplicationGdiag (E := E) i * K * (Module.finrank ℝ E : ℝ) ^ 2 *
        ∑ l ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) :=
  riemannianFiberNormSq_iteratedCovGrad_deTurckPrincipalCometricCoeff_le
    (I := I) (M := M) g₀ g₁ hK hKb i x

omit [I.Boundaryless] in
theorem exists_ricciDeTurckPrincipalCoefficient_sub_pointwise_jet_bound
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
              - Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀)).toSection x)
      ≤ C i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection
              x) := by
  obtain ⟨K, hK_nn, hK_bound⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 4 2 (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
  refine ⟨fun i => (10 / 4 : ℝ) * diagonalGridGrowthFactor (E := E) i * K * (Module.finrank ℝ E : ℝ)
    ^ 2,
    ?_, ?_⟩
  · intro i
    have happ : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := by
      rw [diagonalGridGrowthFactor]; positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) happ) hK_nn) (sq_nonneg _)
  · intro g₁ i x
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_ricciDeTurckPrincipalCoefficient_sub_le (I := I)
      (M := M)
      g₀ g₁ i x) ?_
    have hH3 := riemannianFiberNormSq_iteratedCovGrad_deTurckPrincipalCometricCoeff_le (I := I) (M := M)
      g₀ g₁ hK_nn hK_bound i x
    calc (10 / 4 : ℝ) * riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
              (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x)
        ≤ (10 / 4 : ℝ) * (diagonalGridGrowthFactor (E := E) i * K * (Module.finrank ℝ E : ℝ) ^ 2 *
            ∑ l ∈ Finset.range (i + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
                  (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x)) :=
          mul_le_mul_of_nonneg_left hH3 (by norm_num)
      _ = (10 / 4 : ℝ) * diagonalGridGrowthFactor (E := E) i * K * (Module.finrank ℝ E : ℝ) ^ 2 *
            ∑ l ∈ Finset.range (i + 1),
              riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 l
                  (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
        simp only [mul_assoc]

omit [I.Boundaryless] in
theorem exists_deTurckPrincipalCometricCoeff_pointwise_jet_bound
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
        C i * ∑ j ∈ Finset.range (i + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection
              x) := by
  obtain ⟨K, hK_nn, hK_bound⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 4 2 (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i * K * (Module.finrank ℝ E : ℝ) ^ 2, ?_, ?_⟩
  · intro i
    have happ : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) i := by
      rw [diagonalGridGrowthFactor]; positivity
    exact mul_nonneg (mul_nonneg happ hK_nn) (sq_nonneg _)
  · intro g₁ i x
    exact riemannianFiberNormSq_iteratedCovGrad_deTurckPrincipalCometricCoeff_le (I := I) (M := M)
      g₀ g₁ hK_nn hK_bound i x

private lemma real_mul_cube_pair (n k v : ℝ) :
    (n * k) * (n ^ 2 * v) = (n ^ 3 * k) * v := by
  ring

omit [I.Boundaryless] in
theorem coeff_grad_riemannianFiberNormSq_le
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 3 x
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 4 2
            (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g₀ 2 3 x
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 2 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
  obtain ⟨K, hK, hKpt⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 4 2 (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2)
  let n : ℝ := Module.finrank ℝ E
  refine ⟨n ^ 3 * K, mul_nonneg (by positivity) hK, ?_⟩
  intro g₁ x
  let Λ := metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁
  let D := DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2
  let S := Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 Λ
  have hgrad :
      CovariantGradient.covGrad (I := I) (M := M) g₀ 4 2
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁) =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 5 3
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 4 2 D)
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 4 4 S) := by
    rw [deTurckPrincipalCometricCoeff_eq_operatorFieldComposition_doubleTrace_slotInsertEndo
      (I := I) (M := M) g₀ g₁]
    change CovariantGradient.covGrad (I := I) (M := M) g₀ 4 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 4 4 2 D S) = _
    rw [OperatorField.covGrad_operatorFieldComposition_eq,
      DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_covGrad_eq_zero (I := I) g₀ 2,
      DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_left, zero_add]
  rw [hgrad, OperatorField.operatorFieldComposition_toSection]
  refine le_trans
    (OperatorField.riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 4 5 3 x
      (show TensorRSSpace 5 3 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 4 2 D).toSection x)
      (show TensorRSSpace 4 5 I x from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 4 4 S).toSection x)) ?_
  have hD : riemannianFiberNormSq (I := I) (M := M) g₀ 5 3 x
      ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 4 2 D).toSection x) ≤ n * K := by
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g₀ 4 2 D x]
    exact mul_le_mul_of_nonneg_left (hKpt x) (by positivity)
  have hS : riemannianFiberNormSq (I := I) (M := M) g₀ 4 5 x
      ((CovariantGradient.covGrad (I := I) (M := M) g₀ 4 4 S).toSection x) ≤
        n ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 2 3 x
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 2 2
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) := by
    have hs := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_succ_succ_le
      (I := I) (M := M) g₀ Λ 1 x
    simpa only [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero,
      Nat.reduceAdd, Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc] using hs
  have hright : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 4 5 x
      ((CovariantGradient.covGrad (I := I) (M := M) g₀ 4 4 S).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 4 5 x _
  calc
    riemannianFiberNormSq (I := I) (M := M) g₀ 5 3 x
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 4 2 D).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 5 x
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 4 4 S).toSection x)
        ≤ (n * K) * riemannianFiberNormSq (I := I) (M := M) g₀ 4 5 x
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 4 4 S).toSection x) :=
      mul_le_mul_of_nonneg_right hD hright
    _ ≤ (n * K) * (n ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 3 x
            ((CovariantGradient.covGrad (I := I) (M := M) g₀ 2 2
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x)) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg (by positivity) hK)
    _ = (n ^ 3 * K) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 3 x
            ((CovariantGradient.covGrad (I := I) (M := M) g₀ 2 2
              (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x) :=
      real_mul_cube_pair n K _

omit [I.Boundaryless] in
theorem coeff_jet_l2_sq
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ (g₁ : SmoothRiemannianMetric I M) (i : ℕ),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
          (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
        C i * ∑ j ∈ Finset.range (i + 1),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)‖ ^ 2 := by
  obtain ⟨C, hC_nn, hC⟩ :=
    exists_deTurckPrincipalCometricCoeff_pointwise_jet_bound
      (I := I) (M := M) g₀
  refine ⟨C, hC_nn, ?_⟩
  intro g₁ i
  have hF_int : MeasureTheory.Integrable
      (fun x => C i * ∑ j ∈ Finset.range (i + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (MeasureTheory.integrable_finsetSum (Finset.range (i + 1))
      (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g₀ 2 (2 + j)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)))).const_mul (C i)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g₀ 4 (2 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
      (deTurckPrincipalCometricCoeff (I := I) (M := M) g₀ g₁))
    (fun x => C i * ∑ j ∈ Finset.range (i + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)).toSection x))
    hF_int (fun x => hC g₁ i x)
  refine hnorm.trans (le_of_eq ?_)
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum (Finset.range (i + 1))
    (fun j _ => Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g₀ 2 (2 + j)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
        (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁)))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [SmoothCcTensor.norm_def (I := I) (M := M)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
      (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))]
  exact (Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
    (I := I) (M := M) g₀ 2 (2 + j)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 j
      (inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁))).symm




end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric

end
