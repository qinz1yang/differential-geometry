module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondCovariantDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Action



open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def secondOrderActionCore
    (g : SmoothRiemannianMetric I M) (A : Remainder.LowerScaleActionCoefficients g)
    (σ : ℝ) :
    SmoothCcTensor g 0 2 →ₗ[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ where
  toFun := fun W =>
    TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 σ
      (A.secondOrderAction (I := I) (M := M) W)
  map_add' := fun W V => by
    simp only [Remainder.LowerScaleActionCoefficients.secondOrderAction, iteratedCovGrad_add,
      OperatorField.Basic.Spectral.operatorFieldApplication_add_right, TensorHilbert.CovariantJet.ccTensorToHs_add]
  map_smul' := fun c W => by
    simp only [RingHom.id_apply, Remainder.LowerScaleActionCoefficients.secondOrderAction,
      iteratedCovGrad_smul, OperatorField.Basic.Spectral.operatorFieldApplication_smul_right, TensorHilbert.CovariantJet.ccTensorToHs_smul]

noncomputable def Remainder.LowerScaleActionCoefficients.secondOrderActionFourthToSecondOrder
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (4 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) :=
  secondCovariantDerivativeApplication (I := I) (M := M) g 2 2 A.secondOrderCoefficient

noncomputable def Remainder.LowerScaleActionCoefficients.secondOrderActionThirdToFirstOrder
    {g : SmoothRiemannianMetric I M} (A : LowerScaleActionCoefficients g) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ) :=
  (secondOrderActionCore (I := I) (M := M) g A (1 : ℝ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ))

omit [BoundarylessManifold I M] in
theorem secondOrderAction_sobolev_extension_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : Remainder.LowerScaleActionCoefficients g) (B : ℝ), 0 ≤ B →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              (A.secondOrderCoefficient.toSection x) ≤ B ^ 2) →
        covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient ≤ B ^ 2 →
        ‖A.secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤ C * B ∧
        ‖A.secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤ C * B ∧
        (∀ W : SmoothCcTensor g 0 2,
          A.secondOrderActionFourthToSecondOrder (I := I) (M := M)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) W) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (A.secondOrderAction (I := I) (M := M) W)) ∧
        (∀ W : SmoothCcTensor g 0 2,
          A.secondOrderActionThirdToFirstOrder (I := I) (M := M)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
              (A.secondOrderAction (I := I) (M := M) W)) ∧
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
            (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
              (A.secondOrderActionFourthToSecondOrder (I := I) (M := M)) =
          (A.secondOrderActionThirdToFirstOrder (I := I) (M := M)).comp
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
              (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num)) := by
  obtain ⟨Ch, hCh, hhigh⟩ :=
    secondCovariantDerivativeApplication_norm (I := I) (M := M) hDim g 2 2
  obtain ⟨Cl, hCl, hlow⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_sobolev_norm_apply_second_deriv_le_of_h2_h3 (I := I) (M := M) hDim g 2 2
  let C : ℝ := Ch + Cl
  refine ⟨C, add_nonneg hCh hCl, ?_⟩
  intro A B hB hsup hjet
  have hdense4 : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (4 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hdense3 : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hlowMap :
      ∀ W : SmoothCcTensor g 0 2,
        ‖secondOrderActionCore (I := I) (M := M) g A (1 : ℝ) W‖ ≤
          (Cl * B) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ := by
    intro W
    change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 A.secondOrderCoefficient
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))‖ ≤ _
    simpa only [covariantJetNormSq, Nat.reduceAdd] using
      hlow A.secondOrderCoefficient W B hB hsup hjet
  have hHiNorm :
      ‖A.secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤ Ch * B := by
    simpa only [Remainder.LowerScaleActionCoefficients.secondOrderActionFourthToSecondOrder, covariantJetNormSq] using
      hhigh A.secondOrderCoefficient B hB hjet
  have hLoNorm :
      ‖A.secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤ Cl * B := by
    unfold Remainder.LowerScaleActionCoefficients.secondOrderActionThirdToFirstOrder
    exact LinearMap.opNorm_extendOfNorm_le
      hdense3 (mul_nonneg hCl hB) hlowMap
  have hHiCore (W : SmoothCcTensor g 0 2) :
      A.secondOrderActionFourthToSecondOrder (I := I) (M := M)
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) W) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (A.secondOrderAction (I := I) (M := M) W) := by
    simpa only [Remainder.LowerScaleActionCoefficients.secondOrderActionFourthToSecondOrder, Remainder.LowerScaleActionCoefficients.secondOrderAction] using
      secondCovariantDerivativeApplication_ccTensorToHs (I := I) (M := M) hDim g 2 2 A.secondOrderCoefficient W
  have hLoCore (W : SmoothCcTensor g 0 2) :
      A.secondOrderActionThirdToFirstOrder (I := I) (M := M)
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (A.secondOrderAction (I := I) (M := M) W) := by
    change
      ((secondOrderActionCore (I := I) (M := M) g A (1 : ℝ)).extendOfNorm
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)))
          ((ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) W) =
        (secondOrderActionCore (I := I) (M := M) g A (1 : ℝ)) W
    apply LinearMap.extendOfNorm_eq hdense3
    exact ⟨Cl * B, hlowMap⟩
  have hHiNorm' :
      ‖A.secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤ C * B :=
    hHiNorm.trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hCl) hB)
  have hLoNorm' :
      ‖A.secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤ C * B :=
    hLoNorm.trans
      (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hCh) hB)
  refine ⟨hHiNorm', hLoNorm', hHiCore, hLoCore, ?_⟩
  let L :=
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
        (A.secondOrderActionFourthToSecondOrder (I := I) (M := M))
  let R :=
    (A.secondOrderActionThirdToFirstOrder (I := I) (M := M)).comp
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num))
  have hfun : (L : _ → _) = R :=
    hdense4.equalizer L.continuous R.continuous (by
      funext W
      simp only [Function.comp_apply, L, R, ccToHsLin_apply,
        ContinuousLinearMap.comp_apply]
      rw [hHiCore]
      have hin :
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
              (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) W) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W := by
        apply Tensor.SobolevScale.TensorHs.ext
        funext i
        simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
      rw [hin, hLoCore]
      apply Tensor.SobolevScale.TensorHs.ext
      funext i
      simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff])
  apply ContinuousLinearMap.ext
  intro W
  exact congrFun hfun W

private noncomputable def secondOrderCoefficientDifference
    {g : SmoothRiemannianMetric I M}
    (A B : Remainder.LowerScaleActionCoefficients g) : Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := 0
  firstOrderCoefficient := 0
  secondOrderCoefficient := A.secondOrderCoefficient - B.secondOrderCoefficient

omit [BoundarylessManifold I M] in
theorem secondOrderActionFourthToSecondOrder_ccTensorToHs
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : Remainder.LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) :
    A.secondOrderActionFourthToSecondOrder (I := I) (M := M)
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) W) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (A.secondOrderAction (I := I) (M := M) W) := by
  simpa only [Remainder.LowerScaleActionCoefficients.secondOrderActionFourthToSecondOrder, Remainder.LowerScaleActionCoefficients.secondOrderAction] using
    secondCovariantDerivativeApplication_ccTensorToHs (I := I) (M := M) hDim g 2 2 A.secondOrderCoefficient W

omit [BoundarylessManifold I M] in
theorem secondOrderActionThirdToFirstOrder_ccTensorToHs
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : Remainder.LowerScaleActionCoefficients g)
    (W : SmoothCcTensor g 0 2) :
    A.secondOrderActionThirdToFirstOrder (I := I) (M := M)
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        (A.secondOrderAction (I := I) (M := M) W) := by
  obtain ⟨C, hC, hpair⟩ := secondOrderAction_sobolev_extension_bounds (I := I) (M := M) hDim g
  obtain ⟨K, hK, hpoint⟩ :=
    Analysis.Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
      (I := I) (M := M) g 4 2 A.secondOrderCoefficient
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient
  let B : ℝ := Real.sqrt (K + J)
  have hJ : 0 ≤ J := by
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : 0 ≤ K + J := add_nonneg hK hJ
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 = K + J := by
    simpa only [B] using Real.sq_sqrt hsum
  have hpointB : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (A.secondOrderCoefficient.toSection x) ≤ B ^ 2 := by
    intro x
    rw [hBsq]
    exact (hpoint x).trans (le_add_of_nonneg_right hJ)
  have hjetB :
      covariantJetNormSq (I := I) (M := M) g 2 A.secondOrderCoefficient ≤ B ^ 2 := by
    rw [hBsq]
    exact le_add_of_nonneg_left hK
  exact (hpair A B hB hpointB hjetB).2.2.2.1 W

omit [BoundarylessManifold I M] in
theorem secondOrderAction_sobolev_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (A : Remainder.LowerScaleActionCoefficients g) :
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
          (A.secondOrderActionFourthToSecondOrder (I := I) (M := M)) =
      (A.secondOrderActionThirdToFirstOrder (I := I) (M := M)).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
          (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num)) := by
  let L :=
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
      (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
        (A.secondOrderActionFourthToSecondOrder (I := I) (M := M))
  let R :=
    (A.secondOrderActionThirdToFirstOrder (I := I) (M := M)).comp
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num))
  have hdense4 : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (4 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hfun : (L : _ → _) = R :=
    hdense4.equalizer L.continuous R.continuous (by
      funext W
      simp only [Function.comp_apply, L, R, ccToHsLin_apply,
        ContinuousLinearMap.comp_apply]
      rw [secondOrderActionFourthToSecondOrder_ccTensorToHs (I := I) (M := M) hDim g A]
      have hin :
          Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
              (r := 0) (s := 2) (show (3 : ℝ) ≤ 4 by norm_num)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) W) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W := by
        apply Tensor.SobolevScale.TensorHs.ext
        funext i
        simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
      rw [hin, secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g A]
      apply Tensor.SobolevScale.TensorHs.ext
      funext i
      simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff])
  apply ContinuousLinearMap.ext
  intro W
  exact congrFun hfun W

omit [BoundarylessManifold I M] in
theorem secondOrderAction_sobolev_extension_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A B : Remainder.LowerScaleActionCoefficients g) (R : ℝ), 0 ≤ R →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              ((A.secondOrderCoefficient - B.secondOrderCoefficient).toSection x) ≤ R ^ 2) →
        covariantJetNormSq (I := I) (M := M) g 2 (A.secondOrderCoefficient - B.secondOrderCoefficient) ≤ R ^ 2 →
        ‖A.secondOrderActionFourthToSecondOrder (I := I) (M := M) -
            B.secondOrderActionFourthToSecondOrder (I := I) (M := M)‖ ≤ C * R ∧
        ‖A.secondOrderActionThirdToFirstOrder (I := I) (M := M) -
            B.secondOrderActionThirdToFirstOrder (I := I) (M := M)‖ ≤ C * R := by
  obtain ⟨C, hC, hpair⟩ := secondOrderAction_sobolev_extension_bounds (I := I) (M := M) hDim g
  refine ⟨C, hC, ?_⟩
  intro A B R hR hpoint hjet
  let D : Remainder.LowerScaleActionCoefficients g := secondOrderCoefficientDifference A B
  have hDpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (D.secondOrderCoefficient.toSection x) ≤ R ^ 2 := by
    simpa only [D, secondOrderCoefficientDifference] using hpoint
  have hDjet :
      covariantJetNormSq (I := I) (M := M) g 2 D.secondOrderCoefficient ≤ R ^ 2 := by
    simpa only [D, secondOrderCoefficientDifference] using hjet
  obtain ⟨hDhi, hDlo, hDhiCore, hDloCore, _⟩ :=
    hpair D R hR hDpoint hDjet
  have hdense4 : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (4 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hdense3 : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hHi :
      D.secondOrderActionFourthToSecondOrder (I := I) (M := M) =
        A.secondOrderActionFourthToSecondOrder (I := I) (M := M) -
          B.secondOrderActionFourthToSecondOrder (I := I) (M := M) := by
    let L := D.secondOrderActionFourthToSecondOrder (I := I) (M := M)
    let Q := A.secondOrderActionFourthToSecondOrder (I := I) (M := M) -
      B.secondOrderActionFourthToSecondOrder (I := I) (M := M)
    have hfun : (L : _ → _) = Q :=
      hdense4.equalizer L.continuous Q.continuous (by
        funext W
        simp only [Function.comp_apply, L, Q, ccToHsLin_apply,
          sub_apply]
        rw [hDhiCore,
          secondOrderActionFourthToSecondOrder_ccTensorToHs (I := I) (M := M) hDim g A W,
          secondOrderActionFourthToSecondOrder_ccTensorToHs (I := I) (M := M) hDim g B W]
        simp only [D, secondOrderCoefficientDifference, Remainder.LowerScaleActionCoefficients.secondOrderAction, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
        simpa only [ccToHsLin_apply] using
          map_sub (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 A.secondOrderCoefficient
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B.secondOrderCoefficient
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)))
    apply ContinuousLinearMap.ext
    intro W
    exact congrFun hfun W
  have hLo :
      D.secondOrderActionThirdToFirstOrder (I := I) (M := M) =
        A.secondOrderActionThirdToFirstOrder (I := I) (M := M) -
          B.secondOrderActionThirdToFirstOrder (I := I) (M := M) := by
    let L := D.secondOrderActionThirdToFirstOrder (I := I) (M := M)
    let Q := A.secondOrderActionThirdToFirstOrder (I := I) (M := M) -
      B.secondOrderActionThirdToFirstOrder (I := I) (M := M)
    have hfun : (L : _ → _) = Q :=
      hdense3.equalizer L.continuous Q.continuous (by
        funext W
        simp only [Function.comp_apply, L, Q, ccToHsLin_apply,
          sub_apply]
        rw [hDloCore,
          secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g A W,
          secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g B W]
        simp only [D, secondOrderCoefficientDifference, Remainder.LowerScaleActionCoefficients.secondOrderAction, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
        simpa only [ccToHsLin_apply] using
          map_sub (ccToHsLin (I := I) (M := M) g 2 (1 : ℝ))
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 A.secondOrderCoefficient
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 B.secondOrderCoefficient
              (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)))
    apply ContinuousLinearMap.ext
    intro W
    exact congrFun hfun W
  constructor
  · rwa [← hHi]
  · rwa [← hLo]



end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Action

end
