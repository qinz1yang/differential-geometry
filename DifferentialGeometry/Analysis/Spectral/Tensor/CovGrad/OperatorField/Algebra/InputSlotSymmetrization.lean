module

public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.InputSlotSymmetrization.Defs
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
@[simp] lemma ccSlotSwapField_toSection (g : SmoothRiemannianMetric I M) (x : M) :
    (ccInputSlotSwapField (I := I) (M := M) g).toSection x =
      ccSlotSwapFib (I := I) (M := M) x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
lemma ccInputSlotSymm_toSection (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (x : M) :
    (ccInputSlotSymm (I := I) (M := M) g C).toSection x =
      (1 / 2 : ℝ) • (C.toSection x +
        (show TensorRSSpace 2 2 I x from
          (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from C.toSection x).comp
            (inputSlotSwapFib (I := I) (M := M) x))) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [CompleteSpace E] [SigmaCompactSpace M] in
theorem ccInputSlotSymm_sub (g : SmoothRiemannianMetric I M)
    (C D : SmoothCcTensor g 2 2) :
    ccInputSlotSymm (I := I) (M := M) g C -
        ccInputSlotSymm (I := I) (M := M) g D =
      ccInputSlotSymm (I := I) (M := M) g (C - D) := by
  have hC : ccInputSlotSymm (I := I) (M := M) g C =
      (1 / 2 : ℝ) • (C + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
        (ccInputSlotSwapField (I := I) (M := M) g)) := rfl
  have hD : ccInputSlotSymm (I := I) (M := M) g D =
      (1 / 2 : ℝ) • (D + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 D
        (ccInputSlotSwapField (I := I) (M := M) g)) := rfl
  have hCD : ccInputSlotSymm (I := I) (M := M) g (C - D) =
      (1 / 2 : ℝ) • (C - D + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 (C - D)
        (ccInputSlotSwapField (I := I) (M := M) g)) := rfl
  rw [hC, hD, hCD]
  rw [OperatorField.operatorFieldComposition_sub_left]
  module

omit [CompleteSpace E] in
theorem exists_ccInputSlotSymm_covariantJetNormSq_two_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ C : SmoothCcTensor g 2 2,
        covariantJetNormSq (I := I) (M := M) g 2
            (ccInputSlotSymm (I := I) (M := M) g C) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 C := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let Ks : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (ccSlotSwapField (I := I) (M := M) g)
  let K : ℝ := 2 * (1 + Ca * Ks)
  have hKs : 0 ≤ Ks := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hK : 0 ≤ K :=
    mul_nonneg (by norm_num) (add_nonneg (by norm_num) (mul_nonneg hCa hKs))
  refine ⟨K, hK, ?_⟩
  intro C
  have hC0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C
  have happ' :
      covariantJetNormSq (I := I) (M := M) g 2
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 C * Ks := by
        simpa only [Ks] using happ C
          (ccSlotSwapField (I := I) (M := M) g)
      _ = (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C := by ring
  unfold ccInputSlotSymm
  rw [covariantJetNormSq_smul]
  have hsum0 := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
    (C + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
      (ccSlotSwapField (I := I) (M := M) g))
  calc
    ((1 : ℝ) / 2) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (C + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g)) ≤
      covariantJetNormSq (I := I) (M := M) g 2
        (C + OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
          (ccSlotSwapField (I := I) (M := M) g)) := by
      nlinarith only [hsum0]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 C +
        covariantJetNormSq (I := I) (M := M) g 2
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 C
            (ccSlotSwapField (I := I) (M := M) g))) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 C _
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 C +
        (Ca * Ks) * covariantJetNormSq (I := I) (M := M) g 2 C) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl happ') (by norm_num)
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 C := by
      simp only [K]
      ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
private theorem ccSwap_app
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSwapField (I := I) (M := M) g) W =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) W := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [domDomCongrSection_unitModel]
  refine ContinuousMultilinearMap.ext fun v => ?_
  rw [Tensor.CovGrad.UnitModel.unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    ccSlotSwapField_toSection]
  change Tensor0SSpace.toModel
      (slotSwapFib (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) v =
    (ContinuousMultilinearMap.domDomCongr
      (Equiv.swap (0 : Fin 2) 1)
      (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 W x)) v
  rw [slotSwapFib_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] [CompleteSpace E] in
theorem operatorFieldApply_ccInputSlotSymm
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 2 2)
    (W : SmoothCcTensor g 0 2) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ccInputSlotSymm (I := I) (M := M) g C) W =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C
        (SectionDifference.ccTensor02Symm (I := I) (M := M) g W) := by
  unfold ccInputSlotSymm
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, ← OperatorField.operatorFieldApply_assoc,
    ccSwap_app (I := I) (M := M) g W]
  unfold SectionDifference.ccTensor02Symm
  rw [OperatorField.Basic.Spectral.operatorFieldApplication_smul_right, OperatorField.Basic.Spectral.operatorFieldApplication_add_right]

end Spectral
end Analysis
end DifferentialGeometry

end
