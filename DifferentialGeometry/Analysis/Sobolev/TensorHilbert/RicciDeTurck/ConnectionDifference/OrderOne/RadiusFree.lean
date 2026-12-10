module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.RadiusFree
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.OperatorComposition
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Operator.Tensor
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem permAppEqRs (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g r s s
        (slotPermCc (I := I) (M := M) g σ) S =
      rsDomDomCongrSection (I := I) (M := M) g r s σ S := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply,
    rsDomDomCongrSection_toSection]
  change Tensor0SSpace.toModel
      (Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) σ x
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          S.toSection x) D)) =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        rsDomDomCongr σ (S.toSection x)) D)
  rw [Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, Tensor0SSpace.toModel_ofModel,
    toModel_rsDomDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrderOneKernel_expansion (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁ =
      -(reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 kernelOutputSlotCycleOneThreeTwo
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInputSlotSwapZeroOne
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 kernelOutputSlotSwapOneTwo
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInputSlotCycleZeroOneTwo
        + rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInputSlotSwapZeroOne
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
            (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)) kernelInputSlotCycleZeroOneTwo) := by
  rw [kernelField_eq_neg_term_combination (I := I) (M := M) g₀ g₁]
  simp only [permAppEqRs, kernelInputSlotSwapZeroOne, kernelInputSlotCycleZeroOneTwo]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private lemma iteratedCovGradSmul (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j (c • w) = c • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero]
  | succ j ih => rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, ih, DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma riemannianFiberNormSqSmul (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (c : ℝ) (v : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x (c • v) =
      c ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r s x v := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x (c • v),
    riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x v]
  rw [TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left,
    tensorInnerPointwise_smul_right]
  ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
lemma riemannianFiberNormSq_iteratedCovGrad_neg (g : SmoothRiemannianMetric I M) {r s : ℕ} (l : ℕ) (x : M)
    (X : SmoothCcTensor g r s) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l (-X)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l X).toSection x) := by
  have hneg : (-X) = (-1 : ℝ) • X := by
    rw [neg_smul, one_smul]
  rw [hneg, iteratedCovGradSmul, SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul,
    Pi.smul_apply, riemannianFiberNormSqSmul]
  norm_num

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma riemannianFiberNormSqTermEq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (l : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 σ
            (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
          (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) :=
  DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr (I := I) (M := M) g₀ 3 4 σ
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)
    (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 σ
      (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁))
    (fun y d => by
      rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem insertAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Cins : ℕ → ℝ, (∀ l, 0 ≤ Cins l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁)).toSection x) ≤
          Cins l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 2) := by
  classical
  obtain ⟨Ccd, hCcd_nn, hcd⟩ := DeTurckVectorField.riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_antidiagonalTupleGridWindow_rf (I := I) (M := M) g₀ hδ₀
  have hfr_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  refine ⟨fun l => (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * Ccd l),
    fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCcd_nn l)), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l x
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two (I := I) (M := M) g₀ g₁]
  rw [DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)))
    ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation l x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 2 3
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2 (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)) l x) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀) l x) hfr_nn) ?_
  have hgb : Sobolev.antidiagonalTupleGridWindow
        (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 2) =
      Sobolev.antidiagonalTupleGridWindow
        (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) (l + 2) := rfl
  rw [hgb]
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow
    (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x)) (l + 2) with hW_def
  calc (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + l) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 l
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
      ≤ (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * (Ccd l * W)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hcd g₁ P htie hδ_le hδ0 hδ l x) hfr_nn) hfr_nn
    _ = (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) * Ccd l) * W := by ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem ricciKerAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kk : ℕ → ℝ, (∀ l, 0 ≤ Kk l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l
              (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁)).toSection x) ≤
          Kk l * Sobolev.antidiagonalTupleGridWindow
            (GridWindow.covariantJetFiberNormSqGrid (I := I) (M := M) g₀ P x) (l + 2) := by
  classical
  obtain ⟨Cins, hCins_nn, hins⟩ := insertAntidiagonalTupleGridWindow (I := I) (M := M) g₀ hδ₀
  refine ⟨fun l => 46 * Cins l, fun l => by have := hCins_nn l; linarith, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l x
  set O : SmoothCcTensor g₀ 3 4 := connectionDifferenceContravariantInsertionField (I := I) g₀ g₁ with hO_def
  set A0 : SmoothCcTensor g₀ 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 kernelOutputSlotCycleOneThreeTwo O) kernelInputSlotSwapZeroOne with hA0_def
  set A1 : SmoothCcTensor g₀ 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 kernelOutputSlotSwapOneTwo O) kernelInputSlotCycleZeroOneTwo with hA1_def
  set A2 : SmoothCcTensor g₀ 3 4 :=
    rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks O with hA2_def
  set A3 : SmoothCcTensor g₀ 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneThreeTwo O) kernelInputSlotSwapZeroOne with hA3_def
  set A4 : SmoothCcTensor g₀ 3 4 :=
    reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
      (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 ConnectionDifference.OrderOne.ricciQuadraticPermutationCycleZeroOneTwo O) kernelInputSlotCycleZeroOneTwo with hA4_def
  set F : SmoothCcTensor g₀ 3 4 → ℝ := fun X =>
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + l) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 l X).toSection x) with hF_def
  have hFnn : ∀ X, 0 ≤ F X := fun X => riemannianFiberNormSq_nonneg _ _ _ _ _
  have hFadd : ∀ X Y : SmoothCcTensor g₀ 3 4, F (X + Y) ≤ 2 * F X + 2 * F Y := by
    intro X Y
    simp only [hF_def]
    rw [iteratedCovGrad_add (I := I) g₀ 3 4 l X Y, SmoothCcTensor.toSection_add,
      ContMDiffSection.coe_add, Pi.add_apply]
    exact riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 3 (4 + l) x _ _
  have harm : ∀ (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      F (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 σ O) ρ) = F O := by
    intro σ ρ
    simp only [hF_def]
    rw [DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq (I := I) (M := M) g₀ 3 4
      (rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 σ O) ρ l x]
    exact riemannianFiberNormSqTermEq (I := I) (M := M) g₀ g₁ σ l x
  have h0 : F A0 = F O := harm _ _
  have h1 : F A1 = F O := harm _ _
  have h2 : F A2 = F O := riemannianFiberNormSqTermEq (I := I) (M := M) g₀ g₁ ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks l x
  have h3 : F A3 = F O := harm _ _
  have h4 : F A4 = F O := harm _ _
  have hOnn : 0 ≤ F O := hFnn O
  have hsum : F (A0 + A1 + A2 + A3 + A4) ≤ 46 * F O := by
    have s01 := hFadd A0 A1
    have s012 := hFadd (A0 + A1) A2
    have s0123 := hFadd (A0 + A1 + A2) A3
    have s01234 := hFadd (A0 + A1 + A2 + A3) A4
    rw [h0, h1] at s01
    rw [h2] at s012
    rw [h3] at s0123
    rw [h4] at s01234
    linarith
  have hker : F (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) =
      F (A0 + A1 + A2 + A3 + A4) := by
    rw [linearizedRicciConnectionDifferenceOrderOneKernel_expansion (I := I) (M := M) g₀ g₁]
    simp only [hF_def, ← hO_def, ← hA0_def, ← hA1_def, ← hA2_def, ← hA3_def, ← hA4_def]
    exact riemannianFiberNormSq_iteratedCovGrad_neg (I := I) (M := M) g₀ l x (A0 + A1 + A2 + A3 + A4)
  change F (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) ≤ _
  rw [hker]
  refine hsum.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hins g₁ P htie hδ_le hδ0 hδ l x) (by norm_num)

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne

end
