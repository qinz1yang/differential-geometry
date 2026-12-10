module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.MetricPerturbation
public import DifferentialGeometry.Geometry.Operator.Curvature.MonomialContraction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


def deTurckLieCovariantDerivativeDecompositionC2Family (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (ε : Fin 3 → ℝ) (s : ℝ) : SmoothCcTensor g₀ 4 2 :=
  s • ∑ i : Fin 3, ε i • ((1 / 2 : ℝ) •
    (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T)
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T) (q i)
      + DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T)
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T)
        ((q i).trans (Equiv.swap (0 : Fin 4) 1))))

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] lemma deTurckLieCovariantDerivativeDecompositionC2Family_zero (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (ε : Fin 3 → ℝ) :
    deTurckLieCovariantDerivativeDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ q ε 0 = 0 := by
  rw [deTurckLieCovariantDerivativeDecompositionC2Family, zero_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_ccTensorUnitValueSection_domDomCongrSection_swap
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M)
    (p q' : E) :
    Tensor0SSpace.toModel (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
        (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) x)
        ![p, q'] =
      Tensor0SSpace.toModel (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T x)
        ![q', p] := by
  have hbridge : ∀ (S : SmoothCcTensor g₀ 0 2),
      Tensor0SSpace.toModel (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S x) =
        Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x := fun S => rfl
  rw [hbridge, hbridge, Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma eval_ccTensorUnitValueSection_domDomCongrSection_swap
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M)
    (p q' : TangentSpace I x) :
    Tensor0SSpace.eval (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
        (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) x)
        ![p, q'] =
      Tensor0SSpace.eval (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T x)
        ![q', p] := by
  rw [← Tensor0SSpace.toModel_apply_tangent, ← Tensor0SSpace.toModel_apply_tangent]
  exact toModel_ccTensorUnitValueSection_domDomCongrSection_swap (I := I) (M := M) g₀ T x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x q')

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvatureDecompositionMonomialCoeffField_unitValue_trans_swap
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (σ : Equiv.Perm (Fin 4)) :
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T)
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T)
        (σ.trans (Equiv.swap (0 : Fin 4) 1)) =
      DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀
          (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)) σ := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection]
  refine congrArg TensorRSSpace.ofCLM ?_
  refine ContinuousLinearMap.ext (fun G => ?_)
  refine Tensor0SSpace.toModel_injective ?_
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace, DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel]
  have hcons : ∀ (p q' : E) (j : Fin 4),
      (Fin.cons p (Fin.cons q' v) : Fin 4 → E) ((Equiv.swap (0 : Fin 4) 1) j) =
        (Fin.cons q' (Fin.cons p v) : Fin 4 → E) j := by
    intro p q' j
    fin_cases j <;> rfl
  have hstep : ∀ a b : Fin (Module.finrank ℝ E),
      Tensor0SSpace.eval (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T x)
          ![smoothOrthoFrame (I := I) g₁ x a x, smoothOrthoFrame (I := I) g₁ x b x] *
        Tensor0SSpace.toModel (𝕜 := ℝ) G
          (fun i => (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)) v) : Fin 4 → E)
            ((σ.trans (Equiv.swap (0 : Fin 4) 1)) i)) =
      Tensor0SSpace.eval (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T x)
          ![smoothOrthoFrame (I := I) g₁ x a x, smoothOrthoFrame (I := I) g₁ x b x] *
        Tensor0SSpace.toModel (𝕜 := ℝ) G
          (fun i => (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x)) v) : Fin 4 → E) (σ i)) := by
    intro a b
    congr 1
    refine congrArg _ ?_
    funext i
    exact hcons _ _ (σ i)
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hstep a b))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [eval_ccTensorUnitValueSection_domDomCongrSection_swap]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorUnitValueSection_add (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (y : M) :
    ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (S + S') y =
      ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S y +
        ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S' y := by
  have h : ((S + S').toSection y : TensorRSSpace 0 2 I y) =
      (S.toSection y : TensorRSSpace 0 2 I y) + (S'.toSection y : TensorRSSpace 0 2 I y) := by
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  rw [ResidualCoefficient.ccTensorUnitValueSection, ResidualCoefficient.ccTensorUnitValueSection, ResidualCoefficient.ccTensorUnitValueSection, h]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorUnitValueSection_smul (g₀ : SmoothRiemannianMetric I M) (c : ℝ)
    (S : SmoothCcTensor g₀ 0 2) (y : M) :
    ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (c • S) y =
      c • ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S y := by
  have h : ((c • S).toSection y : TensorRSSpace 0 2 I y) =
      c • (S.toSection y : TensorRSSpace 0 2 I y) := by
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]
  rw [ResidualCoefficient.ccTensorUnitValueSection, ResidualCoefficient.ccTensorUnitValueSection, h]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvatureDecompositionMonomialCoeffField_unitValue_add
    (g₀ g₁ : SmoothRiemannianMetric I M) (S S' : SmoothCcTensor g₀ 0 2)
    (σ : Equiv.Perm (Fin 4)) :
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (S + S'))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ (S + S')) σ =
      DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S)
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ
        + DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S')
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S') σ := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection]
  refine ContinuousLinearMap.ext (fun G => ?_)
  refine Tensor0SSpace.toModel_injective ?_
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  have hadd : (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (TensorRSSpace.ofCLM (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ x)
        + TensorRSSpace.ofCLM (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S') σ x))) G =
      DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ x G
        + DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S') σ x G := rfl
  rw [hadd]
  simp only [Tensor0SSpace.toModel_add, add_apply,
    TensorRSSpace.ofCLM]
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace, DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [ccTensorUnitValueSection_add]
  simp only [Tensor0SSpace.eval_add]
  rw [add_mul]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvatureDecompositionMonomialCoeffField_unitValue_smul
    (g₀ g₁ : SmoothRiemannianMetric I M) (c : ℝ) (S : SmoothCcTensor g₀ 0 2)
    (σ : Equiv.Perm (Fin 4)) :
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (c • S))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ (c • S)) σ =
      c • DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S)
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialCoeffField_toSection]
  refine ContinuousLinearMap.ext (fun G => ?_)
  refine Tensor0SSpace.toModel_injective ?_
  refine ContinuousMultilinearMap.ext (fun v => ?_)
  have hsmul : (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (c • TensorRSSpace.ofCLM (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ x))) G =
      c • DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ x G := rfl
  rw [hsmul]
  simp only [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul,
    TensorRSSpace.ofCLM]
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace, DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel, DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [ccTensorUnitValueSection_smul]
  simp only [Tensor0SSpace.eval_smul, smul_eq_mul]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (σ : Equiv.Perm (Fin 4)) :
    (1 / 2 : ℝ) •
      (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T)
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T) σ
        + DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ T)
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ T)
          (σ.trans (Equiv.swap (0 : Fin 4) 1))) =
      DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) σ := by
  rw [show DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) σ =
      DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ ((1 / 2 : ℝ) •
          (T + Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)))
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ ((1 / 2 : ℝ) •
          (T + Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T))) σ from by
    congr 1]
  rw [curvatureDecompositionMonomialCoeffField_unitValue_smul,
    curvatureDecompositionMonomialCoeffField_unitValue_add,
    curvatureDecompositionMonomialCoeffField_unitValue_trans_swap]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (ε : Fin 3 → ℝ) (s : ℝ) :
    deTurckLieCovariantDerivativeDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ q ε s =
      s • ∑ i : Fin 3, ε i •
        DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
            (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)) (q i) := by
  rw [deTurckLieCovariantDerivativeDecompositionC2Family]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  exact curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (q i)




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
