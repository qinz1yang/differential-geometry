module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.ConnectionCommutator
public import DifferentialGeometry.Geometry.Operator.RicciLinearization
import all DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le)
open DifferentialGeometry.Analysis.Multilinear.Curry
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]



omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_addsub4_le (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (x : M) (u v w z : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (u + v - w - z) ≤
      4 * (riemannianFiberNormSq (I := I) (M := M) g r s x u +
        riemannianFiberNormSq (I := I) (M := M) g r s x v +
        riemannianFiberNormSq (I := I) (M := M) g r s x w +
        riemannianFiberNormSq (I := I) (M := M) g r s x z) := by
  have hsplit : u + v - w - z = (u + v) + -(w + z) := by abel
  rw [hsplit]
  have houter := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x (u + v) (-(w + z))
  have hneg : riemannianFiberNormSq (I := I) (M := M) g r s x (-(w + z)) =
      riemannianFiberNormSq (I := I) (M := M) g r s x (w + z) := by
    rw [← neg_one_smul ℝ (w + z), DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    norm_num
  rw [hneg] at houter
  have huv := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x u v
  have hwz := riemannianFiberNormSq_add_le (I := I) (M := M) g r s x w z
  linarith

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem covariantJetJointSmoothness_const_local (g₀ : SmoothRiemannianMetric I M) {r : ℕ}
    (F : SmoothCcTensor g₀ r 2) {δ δ' : ℝ} :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ r
      (fun _ : ℝ => F) (δ := δ) (δ' := δ') := by
  rw [CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness]
  exact (F.toSection.contMDiff.comp contMDiff_fst).contMDiffOn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma norm_add_sq_le_local (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s) :
    ‖A + B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
  have hn := norm_add_le A B
  nlinarith [mul_le_mul hn hn (norm_nonneg (A + B))
      (add_nonneg (norm_nonneg A) (norm_nonneg B)),
    sq_nonneg (‖A‖ - ‖B‖)]

def backgroundRiemannCommWeightKernel (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀
    2 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 (Equiv.swap (1 : Fin 6) 3)
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma cometricDoubleTraceCc_eq_secondMetric (g₀ g₁ : SmoothRiemannianMetric I M) (s : ℕ) :
    cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ s =
      secondMetricCometricDoubleTraceField (I := I) (M := M) g₀ g₁ s := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma backgroundRiemannCommWeightKernel_eq (g₀ : SmoothRiemannianMetric I M) :
    backgroundRiemannCommWeightKernel (I := I) (M := M) g₀ =
      TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.riemannCometricDoubleTraceContraction (I := I) (M := M) g₀ := rfl

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniBackgroundRTermWeight_toModel (g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (m : Fin 4 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) D) m =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x e x), m 1] *
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
            (smoothOrthoFrame (I := I) g₀ x e x) := by
  rw [backgroundRiemannCommWeightKernel_eq]
  simpa only [tangentSpaceModelContinuousLinearEquiv_apply,
    tangentSpaceModelContinuousLinearEquiv_symm_apply] using
    TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.bgRTermWeight_toModel (I := I) (M := M) g₀ x D m

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem palatiniBackgroundRComm_eq_decomposition (g₀ g : SmoothRiemannianMetric I M) :
    CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g 2)
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀) := by
  rw [cometricDoubleTraceCc_eq_secondMetric, backgroundRiemannCommWeightKernel_eq]
  exact TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.bgRCommCoeffField_eq_decomposition (I := I) (M := M) g₀ g

def palatiniRicciContractionWeightA (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))

def palatiniRicciContractionWeightB (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.ricciContractionWeightBPerm
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma palatiniRicciContractionWeightA_eq (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    palatiniRicciContractionWeightA (I := I) (M := M) g₀ S =
      TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.ricciContractionWeightA (I := I) (M := M) g₀ S := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma palatiniRicciContractionWeightB_eq (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    palatiniRicciContractionWeightB (I := I) (M := M) g₀ S =
      TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.ricciContractionWeightB (I := I) (M := M) g₀ S := rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniRicciContractionWeights_unitModel_eq_kernel (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M) (p q v0 v1 : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
        ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (leviCivitaConnection (I := I) g₀) x v0 p q) v1 +
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S x q
          (riemannOp (leviCivitaConnection (I := I) g₀) x v0 p v1) := by
  rw [palatiniRicciContractionWeightA_eq, palatiniRicciContractionWeightB_eq]
  exact
    DifferentialGeometry.Geometry.Operator.ricciContractionWeights_unitModel_eq_riemannKernel
      (I := I) (M := M) g₀ S x p q v0 v1

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniRicciContraction_eq_decomposition (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) :
    ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g₀ g₁ S =
      (-(1 / 2) : ℝ) •
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  have hRHSsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (((-(1 / 2) : ℝ) •
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x)) D) =
      (-(1 / 2) : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x) D) := by
    rw [show ((((-(1 / 2) : ℝ) •
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x)) =
        (-(1 / 2) : ℝ) •
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
            (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                  palatiniRicciContractionWeightB (I := I) (M := M) g₀ S)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl
  rw [hRHSsmul, Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S + palatiniRicciContractionWeightB (I := I) (M := M) g₀
      S)
    x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g₀ g₁ S).toSection x) D) =
      ResidualCoefficient.ricciContractionBiContrFib (I := I) g₀ g₁ S x D from rfl]
  rw [show ResidualCoefficient.ricciContractionBiContrFib (I := I) g₀ g₁ S x =
      ResidualCoefficient.ricciContractionBiContrFibFixedFrame (I := I) g₀ S (smoothOrthoFrame (I := I) g₁ x) x from rfl]
  rw [ResidualCoefficient.ricciContractionBiContrFibFixedFrame_toModel (I := I) g₀ S (smoothOrthoFrame (I := I) g₁ x) x D v]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  have hkernel := ResidualCoefficient.ricciContractionKernelBilin_apply (I := I) g₀ S x
    (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x) v0 v1
  with_unfolding_all
    change
      D.toModel
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x b x)] *
          ResidualCoefficient.ricciContractionKernelBilin (I := I) g₀ S x
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x) v0 v1 =
        (-(1 / 2) : ℝ) *
          (D.toModel
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x a x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x b x)] *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
                palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
              ![v 0, v 1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x a x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (smoothOrthoFrame (I := I) g₁ x b x)])
  rw [hkernel]
  have hfold : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ S +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ S) x
      ![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x)] =
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S x
          (riemannOp (leviCivitaConnection (I := I) g₀) x v0
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x)) v1 +
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ S x
          (smoothOrthoFrame (I := I) g₁ x b x)
          (riemannOp (leviCivitaConnection (I := I) g₀) x v0
            (smoothOrthoFrame (I := I) g₁ x a x) v1) := by
    have h := palatiniRicciContractionWeights_unitModel_eq_kernel g₀ S x
      (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
      v0 v1
    with_unfolding_all
      exact h
  rw [hfold]
  ring

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniRicciContractionWeights_pair_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T) =
      c • (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro t
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  have hdecomp := Sobolev.tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t
  rw [hdecomp, map_smul, map_smul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_apply]
  refine congrArg _ ?_
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T)) x m =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (c • (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) x m
  rw [Tensor.CovGrad.unitModel_smul (I := I) (M := M) g₀ 4 c
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T + palatiniRicciContractionWeightB (I := I) (M := M) g₀
      T) x]
  rw [smul_apply, smul_eq_mul]
  rw [show m = ![m 0, m 1, m 2, m 3] from by
    funext k
    fin_cases k <;> rfl]
  let mt : Fin 4 → TangentSpace I x := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)
  have hfoldc := palatiniRicciContractionWeights_unitModel_eq_kernel g₀ (c • T) x
    (mt 2) (mt 3) (mt 0) (mt 1)
  have hfold := palatiniRicciContractionWeights_unitModel_eq_kernel g₀ T x
    (mt 2) (mt 3) (mt 0) (mt 1)
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T)) x
      ![m 0, m 1, m 2, m 3] = _ at hfoldc
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
        palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) x
      ![m 0, m 1, m 2, m 3] = _ at hfold
  rw [hfoldc, hfold]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensorBilin_smul, Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensorBilin_smul]
  ring

set_option backward.isDefEq.respectTransparency false in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniRicciContractionXi_smul (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (c : ℝ) :
    Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ (c • T) +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ (c • T))) =
    c • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
          palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)) := by
  classical
  rw [palatiniRicciContractionWeights_pair_smul (I := I) (M := M) g₀ T c]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro w
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      ((c • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)) D) =
      c • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) D) from by
    rw [show (((c • Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
            palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x)) =
        c • ((Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
              palatiniRicciContractionWeightB (I := I) (M := M) g₀ T))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]; rfl]
    rfl]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  have hchain : ∀ (X : SmoothCcTensor g₀ 0 4),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) w =
        Tensor0SSpace.toModel D
            ![(fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) 0, (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) 1] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 X x
            (fun k : Fin 4 => (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i)) (Fin.natAdd 2 k)) := by
    intro X
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x)) D) from by
      rw [Tensor.rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
      (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i))
  rw [hchain (c • (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)),
    hchain (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T)]
  rw [Tensor.CovGrad.unitModel_smul (I := I) (M := M) g₀ 4 c
    (palatiniRicciContractionWeightA (I := I) (M := M) g₀ T +
      palatiniRicciContractionWeightB (I := I) (M := M) g₀ T) x]
  rw [smul_apply, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma connectionDifferenceQuadraticMonomial_chartBasis_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (α : M) {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k u v : Fin (Module.finrank ℝ E)) :
    g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α u x))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α v x) =
      ∑ c : Fin (Module.finrank ℝ E),
        (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k j c (extChartAt I α x) -
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α k j c (extChartAt I α x)) *
          ∑ d : Fin (Module.finrank ℝ E),
            (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α u c d (extChartAt I α x) -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α u c d (extChartAt I α x)) *
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x d v := by
  classical
  have houter : ∀ c : Fin (Module.finrank ℝ E),
      g₁.inner x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α c x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α u x))
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α v x) =
        ∑ d : Fin (Module.finrank ℝ E),
          (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α u c d (extChartAt I α x) -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α u c d (extChartAt I α x)) *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x d v := by
    intro c
    rw [DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g₀ α hx c u,
      map_sum, sum_apply]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [map_smul, smul_apply, smul_eq_mul,
      g_inner_eq_chartGramMatrix_basis (I := I) g₁ α x d v]
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g₀ α hx j k,
    map_sum, sum_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [map_smul, smul_apply, map_smul, smul_apply,
    smul_eq_mul, houter c]

omit [CompactSpace M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma connectionDifferenceQuadraticCommKernel_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (m k u v : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ResidualCoefficient.connectionDifferenceIteratedCommKernelBilin (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m p.1) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k p.1)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α u p.1) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α v p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hΓd : ∀ i j c : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ =>
          ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α i j c
              (extChartAt I α p.1) -
            ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α i j c (extChartAt I α p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := fun i j c =>
    (CovariantJetDecomposition.CorrectionFields.correctionField_metricPerturbationPath_chartChristoffel_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α i j c).sub
      (Variation.contMDiffOn_chartChristoffel_const (I := I) g₀ α i j c)
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        (∑ c : Fin (Module.finrank ℝ E),
          (ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α m k c
                (extChartAt I α p.1) -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α m k c (extChartAt I α p.1)) *
            ∑ d : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α u c d
                    (extChartAt I α p.1) -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α u c d (extChartAt I α p.1)) *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 d v) -
        ∑ c : Fin (Module.finrank ℝ E),
          (ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α u k c
                (extChartAt I α p.1) -
              ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α u k c (extChartAt I α p.1)) *
            ∑ d : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α m c d
                    (extChartAt I α p.1) -
                  ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α m c d (extChartAt I α p.1)) *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 d v)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.sub ?_ ?_
    · refine contMDiffOn_finsetSum (fun c _ => ?_)
      refine (hΓd m k c).mul ?_
      refine contMDiffOn_finsetSum (fun d _ => ?_)
      exact (hΓd u c d).mul
        (CovariantJetDecomposition.CorrectionFields.chartGramMatrix_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α d v)
    · refine contMDiffOn_finsetSum (fun c _ => ?_)
      refine (hΓd u k c).mul ?_
      refine contMDiffOn_finsetSum (fun d _ => ?_)
      exact (hΓd m c d).mul
        (CovariantJetDecomposition.CorrectionFields.chartGramMatrix_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α d v)
  refine hcomb.congr (fun p hp => ?_)
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source (I := I)]
    exact hp.1
  rw [ResidualCoefficient.connectionDifferenceIteratedCommutatorKernel_apply,
    connectionDifferenceQuadraticMonomial_chartBasis_eq (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxgood k m u v,
    connectionDifferenceQuadraticMonomial_chartBasis_eq (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxgood k u m v]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniAACommBiContrFib_toModel_chartα (g₀ g : SmoothRiemannianMetric I M)
    (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g x D) v =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (ResidualCoefficient.connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
            Tensor0SSpace.toModel D
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n x),
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x)])) := by
  classical
  let v0 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let v1 : TangentSpace I x :=
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  have hBf_on : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x j x) =
        if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  rw [show ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ g x =
      ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontractionFixedFrame (I := I) g₀ g (smoothOrthoFrame (I := I) g x) x
    from rfl, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontractionFixedFrame_toModel]
  change (∑ a, ∑ b,
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x b x)] *
        ResidualCoefficient.connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g x
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x)
          v0 v1) = _
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g x b x)] *
        ResidualCoefficient.connectionDifferenceIteratedCommKernelBilin (I := I) g₀ g x
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x)
          v0 v1 =
      ResidualCoefficient.connectionDifferenceIteratedCommutatorKernelAtVectors (I := I) g₀ g x v0 v1
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) *
        (biForm₂ToModel (TangentSpace I x)).symm
          (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D)
          (smoothOrthoFrame (I := I) g x a x) (smoothOrthoFrame (I := I) g x b x) := by
    intro a b
    rw [ResidualCoefficient.connectionDifferenceIteratedCommutatorKernelAtVectors_apply,
      biForm₂ToModel_symm_apply (TangentSpace I x)
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D) _ _, mul_comm]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsummand a b))]
  rw [double_frame_bilin_trace_chartα (I := I) g α hxbase
    (ResidualCoefficient.connectionDifferenceIteratedCommutatorKernelAtVectors (I := I) g₀ g x v0 v1)
    ((biForm₂ToModel (TangentSpace I x)).symm
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D))
    (fun a => smoothOrthoFrame (I := I) g x a x) hBf_on]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x m n * t) ?_
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x k l * t) ?_
  rw [ResidualCoefficient.connectionDifferenceIteratedCommutatorKernelAtVectors_apply,
    biForm₂ToModel_symm_apply (TangentSpace I x)
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D) _ _]
  rfl

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma connectionDifferenceQuadraticCommBiContraction_applyY_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯)
    (α : M) (σc : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.toModel
        (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 0) p.1),
          tangentSpaceModelContinuousLinearEquiv (I := I) p.1
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 1) p.1)])
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYpair : ∀ n l : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.toModel (Y p.1)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n p.1),
            tangentSpaceModelContinuousLinearEquiv (I := I) p.1
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l p.1)])
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro n l p₀ hp₀
    have hYon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1 (Y p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hv : ∀ i : Fin 2, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α
            ((![n, l] : Fin 2 → Fin (Module.finrank ℝ E)) i) p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p₀ := fun i =>
      (DifferentialGeometry.Geometry.Metric.Family.InverseMetric.chartBasisVec_jointContMDiffOn (I := I) α
        ((![n, l] : Fin 2 → Fin (Module.finrank ℝ E)) i) p₀
        ⟨hp₀.1, Set.mem_univ _⟩).mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have happly := Multilinear.Bundle.contMDiffWithinAt_section_apply_prod (I := I) 2
      (fun b : M => Y b) (hYon p₀ hp₀)
      (fun i => fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α
        ((![n, l] : Fin 2 → Fin (Module.finrank ℝ E)) i) b) hv
    refine happly.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      congr 1
      funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      fin_cases i <;> rfl
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ m, ∑ n, chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 k l *
          (ResidualCoefficient.connectionDifferenceIteratedCommKernelBilin (I := I) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m p.1) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k p.1)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 0) p.1)
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 1) p.1) *
            Tensor0SSpace.toModel (Y p.1)
              ![tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n p.1),
                tangentSpaceModelContinuousLinearEquiv (I := I) p.1
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l p.1)])))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine contMDiffOn_finsetSum (fun m _ => contMDiffOn_finsetSum (fun n _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn (I := I) g₀ T T'
      hδ hδ' α m n).mul ?_
    refine contMDiffOn_finsetSum (fun k _ => contMDiffOn_finsetSum (fun l _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn (I := I) g₀ T T'
      hδ hδ' α k l).mul ?_
    exact (connectionDifferenceQuadraticCommKernel_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
      α m k (σc 0) (σc 1)).mul (hYpair n l)
  refine hcomb.congr (fun p hp => ?_)
  have hxbase : p.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hp.1
  let vT : Fin 2 → TangentSpace I p.1 :=
    ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 0) p.1,
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 1) p.1]
  let vE : Fin 2 → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (vT i)
  have h := palatiniAACommBiContrFib_toModel_chartα (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxbase (Y p.1) vE
  change Tensor0SSpace.toModel
      (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (vT i)) = _
  simpa [vT, vE] using h

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma palatiniAACommBiContrFibAppY_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) p.1
        (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set gfam : ℝ → SmoothRiemannianMetric I M :=
    fun s => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hgfam
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun z : M => Tensor0SSpace 2 I z) α with he
  set Bcmm := Multilinear.Bundle.continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod metricPerturbationPathDomain_isOpen, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σc : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀ (gfam p.2) p.1 (Y p.1)⟩).2 σc)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σc
    have hscal := connectionDifferenceQuadraticCommBiContraction_applyY_chartCoord_jointContMDiffOn
      (I := I) (M := M) g₀ T T' hδ hδ' Y α σc
    have hscalAt := (hscal p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
            (gfam q.2) q.1 (Y q.1)⟩).2 σc =
          Tensor0SSpace.toModel (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
              (gfam q.2) q.1 (Y q.1))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) q.1
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 0) q.1),
              tangentSpaceModelContinuousLinearEquiv (I := I) q.1
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σc 1) q.1)] := by
      intro q hqbase
      rw [Multilinear.Bundle.continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (gfam q.2) q.1 (Y q.1)⟩).2 =
          (e.linearMapAt ℝ q.1) (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
            (gfam q.2) q.1 (Y q.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have hfiber :
          (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm
              (Tensor0SSpace.toModel
                (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
                  (gfam q.2) q.1 (Y q.1))) =
            ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
              (gfam q.2) q.1 (Y q.1) :=
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply _
      rw [← hfiber]
      have happly := Multilinear.Bundle.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1
        hqbase
        (Tensor0SSpace.toModel (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (gfam q.2) q.1 (Y q.1)))
        (fun j => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (σc j))
      rw [happly]
      change Tensor0SSpace.toModel (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (gfam q.2) q.1 (Y q.1))
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) q.1
            ((trivializationAt E (TangentSpace I) α).symmL ℝ q.1
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (σc j)))) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      have hqbaseT : q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hq.1
      have hqbase : q.1 ∈ e.baseSet := by rw [he]; exact hqbaseT
      exact hcoordinates hqbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σc : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (gfam p.2) p.1 (Y p.1)⟩).2 σc)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_module_iff.mpr (fun σc => hcoordEach σc)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
        (gfam p.2) p.1 (Y p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (gfam p₀.2) p₀.1 (Y p₀.1)⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifferenceIteratedCommutatorBicontraction_metricPerturbationPath_apply_section_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) p.1
        (ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
  palatiniAACommBiContrFibAppY_metricPerturbationPath_jointContMDiffOn (I := I) (M := M) g₀ T 0 hδ hδZ Y

omit [SigmaCompactSpace M] in
theorem ricciOrderZeroConnectionDifferenceCommutatorCoefficientField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)) (δ := δ) (δ' := δ) := by
  classical
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => ResidualCoefficient.connectionDifferenceIteratedCommutatorBicontraction (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ))
    (fun Y => connectionDifferenceIteratedCommutatorBicontraction_metricPerturbationPath_apply_section_jointContMDiffOn
      (I := I) (M := M) g₀ T hδ hδZ Y)
  refine hCLM.congr (fun p _ => ?_)
  rfl

omit [SigmaCompactSpace M] in
theorem ricciOrderZeroBackgroundRCommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)) (δ := δ) (δ' := δ) := by
  classical
  have hperY : ∀ (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) p.1
          (CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1
            (Y p.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) := by
    intro Y
    have hWapp : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SSpace 4 I z) x
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
            (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection x) (Y x))) :=
      ContMDiff.clm_bundle_apply (b := id)
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection.contMDiff Y.contMDiff
    have hWjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
        (fun q : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SSpace 4 I z) q.1
          ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
            (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection q.1) (Y q.1)))
        ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ)) :=
      (hWapp.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hcdtf := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
      g₀ T 0 hδ hδZ
      (fun q : M × ℝ => (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
        (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection q.1) (Y q.1)) hWjoint
    refine hcdtf.congr (fun q _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) q.1 t) ?_
    calc CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) q.1
           (Y q.1)
        = (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
            (CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)).toSection q.1) (Y q.1) := rfl
      _ = (show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 2 I q.1 from
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
              (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2)
              (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀)).toSection q.1) (Y q.1) := by
          rw [palatiniBackgroundRComm_eq_decomposition (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2)]
      _ = CometricDoubleTrace.cometricDoubleTraceFib (I := I)
            (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ q.2) 2 q.1
            ((show Tensor0SSpace 2 I q.1 →L[ℝ] Tensor0SSpace 4 I q.1 from
              (backgroundRiemannCommWeightKernel (I := I) (M := M) g₀).toSection q.1) (Y q.1)) := by
          rw [OperatorField.operatorFieldComposition_toSection]
          rfl
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ => CovariantJetDecomposition.CorrectionFields.backgroundRiemannBiContrFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ)) hperY
  refine hCLM.congr (fun p _ => ?_)
  rfl




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
