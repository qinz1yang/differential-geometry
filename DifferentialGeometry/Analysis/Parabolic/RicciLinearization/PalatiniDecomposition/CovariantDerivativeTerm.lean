module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.EndomorphismTermBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.SlotInsertion
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.EmptyNorm

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
lemma metricCauchySchwarzBound_nonneg (g₀ : SmoothRiemannianMetric I M) (x₀ : M)
    (P : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ) :
    0 ≤ δ := by
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
    have : Nontrivial (TangentSpace I x₀) := by
      have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
        have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
        rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
      exact Module.nontrivial_of_finrank_pos hfr
    exact exists_ne 0
  have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
  have hbound := hδ x₀ v v
  have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
  have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
  by_contra hδc
  have hδc' : δ < 0 := lt_of_not_ge hδc
  have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
    have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
    exact mul_neg_of_neg_of_pos h1 hsqrt_pos
  exact (not_le_of_gt hrhs_neg) (habs_nn.trans hbound)

abbrev deTurckLieCovariantDerivativePairTracePermutation : Equiv.Perm (Fin 6) :=
  TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniToModel_eq_eval {s : ℕ} {x : M} (T : Tensor0SSpace s I x)
    (m : Fin s → E) :
    Tensor0SSpace.toModel T m =
      Tensor0SSpace.eval T
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i)) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma palatiniTermSlotFib_apply_toModel {s : ℕ} {x : M}
    (Term : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (m : Fin (s + 1 + 1) → E) :
    Tensor0SSpace.toModel
        (bilinearSlotInsertCLM (I := I) (M := M) s x Term D) m =
      Tensor0SSpace.toModel
        (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) (s + 1) 0 x
          (Term ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))) D)
        (Matrix.vecTail m) := by
  rw [palatiniToModel_eq_eval, termSlotFib_apply_eval]
  rfl

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply) in
open DifferentialGeometry.Geometry.Metric (inverseMetricSharpFib_g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniPureDT_eq_trace_fullRaised (g₀ g₁ : SmoothRiemannianMetric I M)
    (s : ℕ) :
    cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ s =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ (s + 2) (s + 2) s
        (cometricDoubleTraceField (I := I) g₀ s)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) := by
  exact pairTrace_decomposition (I := I) (M := M) g₀ g₁ s

def cometricDoublePairTraceCoefficient
    (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 6 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 6 4 2
    (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2)
    (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricDoublePairTraceCoefficient_eq_ccOperatorFieldComp_pureTrace
    (g gm : SmoothRiemannianMetric I M) :
    cometricDoublePairTraceCoefficient (I := I) (M := M) g gm =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 4 2
        (pureTrace (I := I) (M := M) g gm 2)
        (pureTrace (I := I) (M := M) g gm 4) := by
  rfl

end

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniPairTraceOp_apply_toModel (g₀ gm : SmoothRiemannianMetric I M)
    (X : SmoothCcTensor g₀ 0 4) (x : M) (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ gm)
            (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
              (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) v =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x b x)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 X x
            ![v 0, v 1, tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) gm x b x)] := by
  classical
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)).toSection x) D with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel D ![w 1, w 3] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 X x ![w 4, w 5, w 0, w 2] := by
    intro w
    rw [hY_def]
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
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtendIter_two_toModel (I := I) (M := M) g₀ X x D
      (fun i => w (TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    · refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ gm)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))).toSection x) D) =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) gm 2 x
        (CometricDoubleTrace.cometricDoubleTraceFib (I := I) gm 4 x Y) from by
    rw [hY_def]
    rw [OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) gm 2 x]
  rw [modelDoubleTrace_apply (E := E) 2 (CometricDoubleTrace.cometricLmodel (I := I) gm x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) gm x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel (CometricDoubleTrace.cometricDoubleTraceFib (I := I) gm 4 x Y))
    (fun j => (v j : E))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cometricDoubleTraceFib_toModel (I := I) gm 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (CometricDoubleTrace.cometricLmodel (I := I) gm x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) gm x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) gm x b x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) gm x b x))
        (fun j => (v j : E))))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hYval]
  rfl

omit [I.Boundaryless] in
private theorem metricComparisonEndomorphismField_iteratedCovGrad_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ S : ℕ → ℝ, (∀ l, 0 ≤ S l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
          Combinatorics.compositionGrid
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) l * S l := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    exists_metricComparisonDifferenceEndomorphismField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cid, hcid_nn, hcid⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
  refine ⟨fun l => 2 * CD l + 2 * cid,
    fun l => by have := hCD_nn l; linarith, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hgrid_nn : 0 ≤ Combinatorics.compositionGrid b l :=
    Combinatorics.compositionGrid_nonneg b hb l
  have hsplit : Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
    rw [Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.metricComparisonEndomorphismField_diff_split (I := I) (M := M) g₀ g₁,
      slotInsertEndoCc_add_local (I := I) (M := M) g₀ 0]
  rw [hsplit]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 1 l _ _ x) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      CD l * Combinatorics.compositionGrid b l := by
    refine le_trans (hCD g₁ T htie hδ_le hδ0 hbound l x) (le_of_eq ?_)
    rw [Combinatorics.compositionGrid]
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤
      cid * Combinatorics.compositionGrid b l := by
    match l with
    | 0 =>
        rw [CovariantGradient.iteratedCovGrad_zero]
        rw [Combinatorics.compositionGrid_zero, mul_one]
        exact hcid x
    | (m + 1) =>
        rw [iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ m]
        rw [palatiniRiemannianFiberNormSq_zero_toSection]
        exact mul_nonneg hcid_nn
          (Combinatorics.compositionGrid_nonneg b hb (m + 1))
  calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x)
      ≤ 2 * (CD l * Combinatorics.compositionGrid b l) +
          2 * (cid * Combinatorics.compositionGrid b l) := by
        have h1 := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        linarith
    _ = Combinatorics.compositionGrid b l * (2 * CD l + 2 * cid) := by ring

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply) in
open DifferentialGeometry.Geometry.Metric (inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma palatiniSlotInsertZero_fullRaisedRev_eq_omRecover
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) =
      Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) om from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) om w]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x om) from by
    rw [Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc_toSection]; rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [show (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) w =
      inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w) from by
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply]]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om
        (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om
        (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w)) from rfl]
  rw [← inverseMetricSharpFib_inner (I := I) g₀ x om
    (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w))]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om)
    (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w))]
  rw [inverseMetricSharpFib_inner (I := I) g₀ x (g0FlatCLM (I := I) g₁ x w)
    (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x w)
        (inverseMetricSharpFib (I := I) g₀ x om) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₁ x w)
        (inverseMetricSharpFib (I := I) g₀ x om) from rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [g₁.symm x w (inverseMetricSharpFib (I := I) g₀ x om)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem fullRev0_eq (g₀ g₁ : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) =
      Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁ :=
  palatiniSlotInsertZero_fullRaisedRev_eq_omRecover (I := I) (M := M) g₀ g₁

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply) in
open DifferentialGeometry.Geometry.Metric (inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma palatiniOmRecover_eq_idEndo_add_raise
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁ =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  rw [show (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x =
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x +
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x +
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)) om =
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om +
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om from rfl]
  apply DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om +
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om) w +
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
            (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w from by
    rw [← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
      ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, map_add, LinearMap.add_apply]]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₁ x (inverseMetricSharpFib (I := I) g₀ x om) from by
    rw [Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc_toSection]; rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀)).toSection x) om =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) om from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) om w]
  rw [show (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀ x) w = w from by
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) om) w =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w from by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    rw [Tensor.cometricRaiseSlot0Field_toSection]
    rw [Tensor.cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 0 x _ om]
    rw [show (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om)
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
              (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w) : ℝ) =
        Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) (0 + 1) x
            (inverseMetricSharpFib (I := I) g₀ x om)
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
              (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w) from rfl]
    rw [DeTurckRicci.VectorField.interior_product_toModel_eval (I := I) (M := M) (0 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) (fun _ : Fin 1 => w)]
    rw [show Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (0 + 2) I x from
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T).toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om))
            (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x w)) =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) g₀ x om),
            tangentSpaceModelContinuousLinearEquiv (I := I) x w] from by
      rw [Tensor.CovGrad.UnitModel.unitModel]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [Fin.cons_zero, Matrix.cons_val_zero]
      · simp only [Fin.cons_succ]
        fin_cases j
        rfl]
    have hunit := CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) x
      (inverseMetricSharpFib (I := I) g₀ x om) w
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₀ x om),
          tangentSpaceModelContinuousLinearEquiv (I := I) x w] = _ at hunit
    rw [hunit, Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm]]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om w =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) om w from rfl]
  rw [← inverseMetricSharpFib_inner (I := I) g₀ x om w]
  rw [g₀.symm x (inverseMetricSharpFib (I := I) g₀ x om) w] at *
  rw [g₁.symm x (inverseMetricSharpFib (I := I) g₀ x om) w]
  rw [htie x w (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [g₀.symm x w (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [show ccTensorBilinSymm (I := I) g₀ T x w (inverseMetricSharpFib (I := I) g₀ x om) =
      ccTensorBilinSymm (I := I) g₀ T x (inverseMetricSharpFib (I := I) g₀ x om) w from by
    rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
    ring]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem omRecover_add
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁ =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) +
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) := by
  exact palatiniOmRecover_eq_idEndo_add_raise (I := I) (M := M) g₀ g₁ T htie

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem palatiniOmRecover_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
              (Tensor.CovGrad.ConnectionDifference.omRecoverEndoCc (I := I) g₀ g₁)).toSection x) ≤
          C l * Sobolev.antidiagonalTupleGridWindow
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) (l + 1) := by
  classical
  obtain ⟨cid, hcid_nn, hcid⟩ := Calculus.Manifold.exists_bound_riemannianFiberNormSq_smoothCcTensor
    (I := I) (M := M) g₀ 1 1
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0 (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))
  refine ⟨fun l => 2 * cid + 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2) + 2,
    fun l => by positivity, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hW1 : (1 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (l + 1) :=
    Sobolev.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hW_nn : (0 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (l + 1) := zero_le_one.trans hW1
  rw [palatiniOmRecover_eq_idEndo_add_raise (I := I) (M := M) g₀ g₁ T htie]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 1 1 l _ _ x) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤ cid := by
    match l with
    | 0 =>
        rw [CovariantGradient.iteratedCovGrad_zero]
        exact hcid x
    | (m + 1) =>
        rw [iteratedCovGrad_slotInsert_self_eq_zero (I := I) (M := M) g₀ m]
        rw [palatiniRiemannianFiberNormSq_zero_toSection]
        exact hcid_nn
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 +
        Sobolev.antidiagonalTupleGridWindow b (l + 1) := by
    rw [Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ 0
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T) l x]
    match l with
    | 0 =>
        have h1 := DifferentialGeometry.Analysis.Sobolev.riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ T hδ0 hbound
          x
        have hδle : δ ^ 2 ≤ (max δ₀ 0) ^ 2 := by
          have h2 : δ ≤ max δ₀ 0 := le_trans hδ_le (le_max_left _ _)
          exact (sq_le_sq₀ hδ0 (le_max_right _ _)).2 h2
        have h3 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + 0) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x) ≤
            (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 := by
          rw [CovariantGradient.iteratedCovGrad_zero]
          refine le_trans h1 ?_
          have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hδle hfr
        exact h3.trans (le_add_of_nonneg_right hW_nn)
    | (m + 1) =>
        have h1 := DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T (m + 1) x
        have h2 : b (m + 1) ≤ Sobolev.antidiagonalTupleGridWindow b (m + 1 + 1) := by
          have h3 : b (m + 1) * Combinatorics.compositionGrid b 0 ≤
              Combinatorics.compositionGrid b (0 + (m + 1)) :=
            Combinatorics.single_factor_mul_compositionGrid_le b hb 0 (m + 1)
              (by omega)
          rw [Combinatorics.compositionGrid_zero, mul_one] at h3
          refine le_trans h3 ?_
          rw [show 0 + (m + 1) = m + 1 from by omega]
          exact Sobolev.antidiagonalTupleGrid_le_window b hb (by omega)
        have hnn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 := by positivity
        calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (m + 1)) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (m + 1)
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T)).toSection x)
            ≤ b (m + 1) := h1
          _ ≤ Sobolev.antidiagonalTupleGridWindow b (m + 1 + 1) := h2
          _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 +
              Sobolev.antidiagonalTupleGridWindow b (m + 1 + 1) := le_add_of_nonneg_left hnn
  have hfrδ_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2 := by positivity
  have hstep : 2 * cid + 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2) +
      2 * Sobolev.antidiagonalTupleGridWindow b (l + 1) ≤
      (2 * cid + 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (max δ₀ 0) ^ 2) + 2) *
        Sobolev.antidiagonalTupleGridWindow b (l + 1) := by
    nlinarith only [hW1, hcid_nn, hfrδ_nn]
  linarith only [hA, hB, hstep]

omit [I.Boundaryless] in
private theorem palatiniLambdaSlotInsert3_gridWindow (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
          C l * Sobolev.antidiagonalTupleGridWindow
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) (l + 1) := by
  classical
  obtain ⟨C, hC_nn, hC⟩ := palatiniOmRecover_gridWindow (I := I) (M := M) g₀
  refine ⟨fun l => (Module.finrank ℝ E : ℝ) ^ 3 * C l,
    fun l => mul_nonneg (by positivity) (hC_nn l), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound l x
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 3
    (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀) l x) ?_
  rw [palatiniSlotInsertZero_fullRaisedRev_eq_omRecover (I := I) (M := M) g₀ g₁]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC g₁ T htie hδ_le hδ0 hbound l x) (by positivity)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifferenceEndomorphism_apply (g₀ gc : SmoothRiemannianMetric I M) (x : M) :
    deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gc x = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gc g₀ x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (g₀ g₁ : SmoothRiemannianMetric I M) :
    ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ =
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁)).toSection x) om) =
      bilinearSlotInsertCLM (I := I) (M := M) 0 x (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁ x) om
      from rfl]
  rw [palatiniTermSlotFib_apply_toModel (I := I) (M := M)
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁ x) om v]
  rw [slotInsertEndoFib_apply_eval]
  rw [show (Function.update (Matrix.vecTail v) 0
        (tangentLinearMapToModel
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          (Matrix.vecTail v 0))) =
      (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))) from by
    funext k
    rw [show k = (0 : Fin 1) from Subsingleton.elim k 0]
    rw [Function.update_self]
    rw [tangentLinearMapToModel_apply]
    rfl]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) =
      ConnectionDifference.connectionDifferencePairing (I := I) g₁ g₀ x om from rfl]
  rw [palatiniToModel_eq_eval]
  rw [Tensor0SSpace.eval_eq]
  rw [ConnectionDifference.connectionDifferencePairing_apply]
  rfl

def bilinearSlotInsertionCoefficientReindexPermFour : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 0, 1, 3] : Fin 4 → Fin 4) i,
   fun i => (![1, 2, 0, 3] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniTermSlotEndoCc_two_eq_reindex_slotExtend (g₀ : SmoothRiemannianMetric I M)
    (Term : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
        (Equiv.swap (0 : Fin 3) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 4 x
  intro w
  have hτ0 : bilinearSlotInsertionCoefficientReindexPermFour (0 : Fin 4) = (2 : Fin 4) := by decide
  have hτ1 : bilinearSlotInsertionCoefficientReindexPermFour (1 : Fin 4) = (0 : Fin 4) := by decide
  have hτ2 : bilinearSlotInsertionCoefficientReindexPermFour (2 : Fin 4) = (1 : Fin 4) := by decide
  have hτ3 : bilinearSlotInsertionCoefficientReindexPermFour (3 : Fin 4) = (3 : Fin 4) := by decide
  set D' : Tensor0SSpace 3 I x := Tensor0SSpace.ofModel
    (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 3) 1)
      (Tensor0SSpace.toModel D)) with hD'_def
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term).toSection x) D) w =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 Term).toSection x) D) =
        bilinearSlotInsertCLM (I := I) (M := M) 2 x (Term x) D from rfl]
    rw [termSlotFib_apply_eval (I := I) (M := M) 2 x (Term x) D w]
    rw [slotInsertEndoFib_apply_natural]
  have e1 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
          (Equiv.swap (0 : Fin 3) 1)).toSection x) D) w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') w := by
    have h1 : ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)))
          (Equiv.swap (0 : Fin 3) 1)).toSection x) D) =
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
            ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') := by
      rw [Tensor.reindexCoefficientInputSlots_toSection]
      rw [Tensor.reindexCoefficientInputSlotsFiber_apply (I := I) 3 4 (Equiv.swap (0 : Fin 3) 1) x
        (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 3 4 bilinearSlotInsertionCoefficientReindexPermFour
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term))).toSection x) D]
      rw [← hD'_def]
      rw [Tensor.rsDomDomCongrSection_toSection]
    exact congrArg (fun t : Tensor0SSpace 4 I x => Tensor0SSpace.eval t w) h1
  have e2 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        rsDomDomCongr bilinearSlotInsertionCoefficientReindexPermFour
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x)) D') w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D')
        (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) := by
    rw [rsDomDomCongr_apply_eval (I := I) (M := M)
      bilinearSlotInsertionCoefficientReindexPermFour
      ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D' w]
  have e3 : Tensor0SSpace.eval
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D')
      (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) =
      Tensor0SSpace.eval
        (bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0))))
        (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term)).toSection x) D') =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 3 x).symm
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x).comp
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D')) from rfl]
    rw [show (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)) =
        Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) from by
      funext k
      refine Fin.cases rfl (fun j => rfl) k]
    have hkey := Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M) (n := 3)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 3 x).symm
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D')))
      (v0 := w (bilinearSlotInsertionCoefficientReindexPermFour 0))
      (vs := Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hkey
    rw [← hkey]
    rfl
  have e4 : Tensor0SSpace.eval
      (bilinearSlotInsertCLM (I := I) (M := M) 1 x (Term x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0))))
      (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))) =
      Tensor0SSpace.eval
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
        (Function.update (Matrix.vecTail
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
          (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)))) := by
    rw [termSlotFib_apply_eval (I := I) (M := M) 1 x (Term x)
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
      (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))]
    rw [slotInsertEndoFib_apply_natural]
    rfl
  have e5 : Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D' (w (bilinearSlotInsertionCoefficientReindexPermFour 0)))
      (Function.update (Matrix.vecTail (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i))))
        0
        (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)))) =
      Tensor0SSpace.eval D'
        (Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
          (Function.update (Matrix.vecTail
            (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
            (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))) :=
    Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M) (n := 2)
      (T := D') (v0 := w (bilinearSlotInsertionCoefficientReindexPermFour 0))
      (vs := Function.update (Matrix.vecTail
        (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
        (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))
  have e6 : Tensor0SSpace.eval D'
      (Fin.cons (w (bilinearSlotInsertionCoefficientReindexPermFour 0))
        (Function.update (Matrix.vecTail
          (Matrix.vecTail (fun i => w (bilinearSlotInsertionCoefficientReindexPermFour i)))) 0
          (Term x (w (bilinearSlotInsertionCoefficientReindexPermFour 1)) (w (bilinearSlotInsertionCoefficientReindexPermFour 2))))) =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [hD'_def, Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
      ← Tensor0SSpace.toModel_apply_tangent]
    congr 1
    funext k
    fin_cases k
    · change ((Term x) (w (bilinearSlotInsertionCoefficientReindexPermFour 1))) (w (bilinearSlotInsertionCoefficientReindexPermFour 2)) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (0 : Fin 3)
      rw [Function.update_self, hτ1, hτ2]
      rfl
    · change w (bilinearSlotInsertionCoefficientReindexPermFour 0) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (1 : Fin 3)
      rw [hτ0, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rfl
    · change w (bilinearSlotInsertionCoefficientReindexPermFour 3) =
        Function.update (Matrix.vecTail w) 0
          (((Term x) (w 0)) (Matrix.vecTail w 0)) (2 : Fin 3)
      rw [hτ3, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rfl
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [hLHS, e1, e2, e3, e4, e5, e6]

omit [SigmaCompactSpace M] [I.Boundaryless] in
lemma palatiniTermSlot2_riemannianFiberNormSq_le (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 j
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  exact riemannianFiberNormSq_iteratedCovGrad_bilinearSlotInsertionCoefficient_two_le
    (I := I) (M := M) g₀
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁)
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero
      (I := I) (M := M) g₀ g₁).symm j x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private def palatiniBilinearSectionSub
    (A B : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :=
  ⟨fun x => A x - B x, A.contMDiff.sub_section B.contMDiff⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private lemma palatiniTermSlot_sub (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ s (palatiniBilinearSectionSub A B) =
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ s A -
        bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ s B := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change termSlotFib (I := I) (M := M) s x (A x - B x) D =
    termSlotFib (I := I) (M := M) s x (A x) D -
      termSlotFib (I := I) (M := M) s x (B x) D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x (A x - B x) D) v =
    Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x (A x) D) v -
      Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x (B x) D) v
  rw [palatiniTermSlotFib_apply_toModel, palatiniTermSlotFib_apply_toModel,
    palatiniTermSlotFib_apply_toModel]
  rw [sub_apply, slotInsertEndoFib_sub_left, sub_apply,
    Tensor0SSpace.toModel_sub, sub_apply]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniTermSlot2_sub_le
    (g₀ : SmoothRiemannianMetric I M)
    (A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)))
    (S : SmoothCcTensor g₀ 1 2)
    (hAS : bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A = S)
    (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 j
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 A)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j S).toSection x) := by
  rw [palatiniTermSlotEndoCc_two_eq_reindex_slotExtend (I := I) (M := M) g₀ A]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g₀ 3 4
    (Equiv.swap (0 : Fin 3) 1) bilinearSlotInsertionCoefficientReindexPermFour
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 2 3
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 A)) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g₀ 2 3
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 A) j x) ?_
  rw [pow_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.termSlotEndoCc_one_eq_reindex_slotExtend (I := I) (M := M) g₀ A]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
    (I := I) (M := M) g₀ 2 3
    (Equiv.swap (0 : Fin 2) 1) (finRotate 3).symm
    (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ 1 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A)) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g₀ 1 2
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A) j x) ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _)
  rw [hAS]

def deTurckLieCovariantDerivativeSecondOrderCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 3 4 :=
  bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_l2 (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 j
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  simpa only [deTurckLieCovariantDerivativeSecondOrderCoefficient] using
    riemannianFiberNormSq_iteratedCovGrad_bilinearSlotInsertionCoefficient_two_le
      (I := I) (M := M) g₀
      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁)
      (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
      (connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero
        (I := I) (M := M) g₀ g₁).symm j x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_sub_l2
    (g₀ g₁ g₂ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 j
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁ -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₂)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ -
              ConnectionDifference.connectionDifferenceSection (I := I) g₂ g₀)).toSection x) := by
  let A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M =>
        TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :=
    palatiniBilinearSectionSub (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁)
      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₂)
  have hA :
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 A =
        ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ - ConnectionDifference.connectionDifferenceSection (I := I) g₂ g₀ := by
    dsimp only [A]
    rw [palatiniTermSlot_sub]
    rw [← connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (I := I) (M := M) g₀ g₁,
      ← connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero (I := I) (M := M) g₀ g₂]
  rw [show deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁ -
      deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₂ =
        bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 A by
    dsimp only [A, deTurckLieCovariantDerivativeSecondOrderCoefficient]
    rw [palatiniTermSlot_sub]]
  exact riemannianFiberNormSq_iteratedCovGrad_bilinearSlotInsertionCoefficient_two_le
    (I := I) (M := M) g₀ A
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀ - ConnectionDifference.connectionDifferenceSection (I := I) g₂ g₀)
    hA j x

noncomputable def palatiniKernelCLM (gA gB : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun v0 => Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gA gB x v0
      map_add' := fun v0 v0' => by
        apply ContinuousLinearMap.ext
        intro p
        apply ContinuousLinearMap.ext
        intro q
        simp only [add_apply]
        exact Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieConnectionDifferenceDerivativeCovKernel_add_left (I := I) gA gB x v0 v0' p q
      map_smul' := fun c v0 => by
        apply ContinuousLinearMap.ext
        intro p
        apply ContinuousLinearMap.ext
        intro q
        simp only [RingHom.id_apply, smul_apply]
        exact Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieConnectionDifferenceDerivativeCovKernel_smul_left (I := I) gA gB x c v0 p q }

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniKernelCLM_apply (gA gB : SmoothRiemannianMetric I M) (x : M)
    (v0 p q : TangentSpace I x) :
    palatiniKernelCLM (I := I) (M := M) gA gB x v0 p q =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gA gB x v0 p q := by
  rw [palatiniKernelCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

noncomputable def palatiniFixLoweredCovec (g₀ gA gB : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 4 I x :=
  letI : NormedAddCommGroup (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := TangentSpace I x) (F := TangentSpace I x) (σ₁₂ := RingHom.id ℝ)
  letI : NormedAddCommGroup
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
    ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := TangentSpace I x) (F := TangentSpace I x →L[ℝ] TangentSpace I x)
      (σ₁₂ := RingHom.id ℝ)
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ from
    { toFun := fun m =>
        g₀.inner x (palatiniKernelCLM (I := I) (M := M) gA gB x (m 1) (m 2) (m 3)) (m 0)
      map_update_add' := by
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        intro _ m i a a'
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
            not_false_eq_true, ContinuousLinearMap.map_add, add_apply]
      map_update_smul' := by
        simp only [RingHom.id_apply]
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        intro _ m i c a
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
            not_false_eq_true, ContinuousLinearMap.map_smul, smul_apply]
      cont := by
        have hK : Continuous (fun m : Fin 4 → TangentSpace I x =>
            palatiniKernelCLM (I := I) (M := M) gA gB x (m 1) (m 2) (m 3)) :=
          (((palatiniKernelCLM (I := I) (M := M) gA gB x).continuous.comp
            (continuous_apply 1)).clm_apply (continuous_apply 2)).clm_apply (continuous_apply 3)
        exact ((g₀.inner x).continuous.comp hK).clm_apply (continuous_apply 0) }
    : Tensor0SSpace 4 I x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredCovec_apply (g₀ gA gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → TangentSpace I x) :
    palatiniFixLoweredCovec (I := I) g₀ gA gB x m =
      g₀.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gA gB x (m 1) (m 2) (m 3)) (m 0) := by
  change g₀.inner x (palatiniKernelCLM (I := I) (M := M) gA gB x (m 1) (m 2) (m 3)) (m 0) = _
  rw [palatiniKernelCLM_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem palatiniFixLoweredCovec_section_contMDiff (g₀ gA gB : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x
        (palatiniFixLoweredCovec (I := I) g₀ gA gB x)) := by
  classical
  let := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (palatiniFixLoweredCovec (I := I) g₀ gA gB x :
        Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I) x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => g₀.inner x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gA gB x (Y (σ 1) x) (Y (σ 2) x) (Y (σ 3) x))
        (Y (σ 0) x)) x₀ :=
    contMDiffAt_deTurckLieConnectionDifferenceDerivativeLoweredScalar (I := I) (M := M) g₀ gA gB
      (Y (σ 0)) (Y (σ 1)) (Y (σ 2)) (Y (σ 3)) x₀
  refine hscalar.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframeEq : ∀ k : Fin 4, e₁.symmL ℝ x (b (σ k)) = (Y (σ k)) x := by
    intro k
    rw [hYx (σ k), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact Trivialization.symmL_apply e₁ hx₁ (b (σ k))
  change palatiniFixLoweredCovec (I := I) g₀ gA gB x (fun k => e₁.symmL ℝ x (b (σ k))) = _
  rw [palatiniFixLoweredCovec_apply]
  rw [hframeEq 0, hframeEq 1, hframeEq 2, hframeEq 3]

def palatiniFixLoweredField (g₀ gA gB : SmoothRiemannianMetric I M) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  ⟨fun x => palatiniFixLoweredCovec (I := I) g₀ gA gB x,
    palatiniFixLoweredCovec_section_contMDiff (I := I) (M := M) g₀ gA gB⟩

def palatiniFixLoweredCc (g₀ gA gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 4 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (palatiniFixLoweredField (I := I) (M := M) g₀ gA gB)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredCc_unitModel (g₀ gA gB : SmoothRiemannianMetric I M) (x : M) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (palatiniFixLoweredCc (I := I) (M := M) g₀ gA gB) x =
      Tensor0SSpace.toModel (palatiniFixLoweredCovec (I := I) g₀ gA gB x) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (palatiniFixLoweredCc (I := I) (M := M) g₀ gA gB).toSection x
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (palatiniFixLoweredField (I := I) (M := M) g₀ gA gB x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniFixLoweredCc_unitModel_apply (g₀ gA gB : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (palatiniFixLoweredCc (I := I) (M := M) g₀ gA gB) x m =
      g₀.inner x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gA gB x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [palatiniFixLoweredCc_unitModel]
  rw [palatiniToModel_eq_eval]
  exact palatiniFixLoweredCovec_apply (I := I) (M := M) g₀ gA gB x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m i))

private def connectionDifferenceQuadraticLoweredCc (g₀ gTerm gOut : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm))
    (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniQuadLowCc_unitModel_apply (g₀ gTerm gOut : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ gTerm gOut) x m
      =
      g₀.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gOut g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gTerm g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ gTerm gOut).toSection x
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      bilinearSlotInsertCLM (I := I) (M := M) 2 x (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
    rw [connectionDifferenceQuadraticLoweredCc, OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [palatiniTermSlotFib_apply_toModel (I := I) (M := M)
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) m]
  rw [slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gOut) x from rfl]
  rw [show (Function.update (Matrix.vecTail m) 0
        (tangentLinearMapToModel
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
          (Matrix.vecTail m 0))) =
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gTerm g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))),
        m 2, m 3] : Fin 3 → E) from by
    funext k
    fin_cases k
    · change Function.update (Matrix.vecTail m) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
            (Matrix.vecTail m 0)) (0 : Fin 3) = _
      rw [Function.update_self]
      rw [tangentLinearMapToModel_apply]
      rfl
    · change Function.update (Matrix.vecTail m) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
            (Matrix.vecTail m 0)) (1 : Fin 3) =
        m 2
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
      rfl
    · change Function.update (Matrix.vecTail m) 0
          (tangentLinearMapToModel
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gTerm x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))
            (Matrix.vecTail m 0)) (2 : Fin 3) =
        m 3
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      rfl]
  rw [palatiniConnectionDifferenceLoweredCc_unitModel_apply (I := I) (M := M) g₀ gOut x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, ContinuousLinearEquiv.symm_apply_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma palatiniConnectionDifference_self_apply (g₀ : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x u v = 0 := by
  have h := DifferentialGeometry.Analysis.Sobolev.connectionDifference_cocycle (I := I) (M := M) g₀ g₀ g₀ x u v
  have h2 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x u v +
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x u v =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x u v := h
  have h3 := add_right_cancel (a := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x u v)
    (b := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x u v) (c := 0)
  apply h3
  rw [zero_add]
  exact h2

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma connectionDifferenceCovDerivOp_sub_eq
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (v0 p q : TangentSpace I x) :
    Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x v0 p q - Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x v0 p q =
      -Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g_bg g₀ x v0 p q
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p v0) q
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x q v0)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v0) q
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) := by
  classical
  have hcc : ∀ u v : TangentSpace I x,
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x u v =
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x u v -
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x u v := by
    intro u v
    have h := DifferentialGeometry.Analysis.Sobolev.connectionDifference_cocycle (I := I)
      (M := M) g₁ g_bg g₀ x u v
    exact eq_sub_of_add_eq h
  have hS1 := DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M)
    g₀ g₁ g_bg x v0 p q
  have hS2 := DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M)
    g₀ g₁ g₀ x v0 p q
  have hS3 := DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M)
    g₀ g_bg g₀ x v0 p q
  rw [hS1, hS2, hS3]
  have hT1 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x p q) v0 =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p q) v0 -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0 := by
    rw [hcc p q, map_sub, sub_apply]
  have hT2 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v0) q =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v0) q -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v0) q :=
    hcc (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p v0) q
  have hT3 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x p
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0) :=
    hcc p (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x q v0)
  have hT4 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0 =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0 -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0 :=
    hcc (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0
  have hT1' : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x p q =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p q -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q := hcc p q
  rw [hT1', hT2, hT3]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p q -
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0 =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x p q) v0 -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x p q) v0 from by
    rw [map_sub, sub_apply]]
  abel

def palatiniSigma2 : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 3, 1, 0] : Fin 4 → Fin 4) i,
   fun i => (![3, 2, 0, 1] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

def palatiniSigma3 : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![2, 1, 3, 0] : Fin 4 → Fin 4) i,
   fun i => (![3, 1, 0, 2] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

def palatiniSigma4 : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![3, 1, 2, 0] : Fin 4 → Fin 4) i,
   fun i => (![3, 1, 2, 0] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

private def deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀
    0 4 :=
  (-1 : ℝ) • palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma2
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
    - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma3
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
    - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma4
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
    - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma2
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g₁)
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma3
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg)
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma4
      (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma palatiniLow0_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₀.inner x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
          Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  classical
  rw [deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc]
  rw [Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_sub, Tensor.CovGrad.unitModel_sub, Tensor.CovGrad.unitModel_sub,
    Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_smul]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  simp only [ContinuousMultilinearMap.domDomCongr_apply]
  rw [palatiniFixLoweredCc_unitModel_apply (I := I) (M := M) g₀ g_bg g₀ x m]
  rw [palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g_bg x
      (fun i => m (palatiniSigma2 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g_bg x
      (fun i => m (palatiniSigma3 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g_bg x
      (fun i => m (palatiniSigma4 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g_bg g₁ x
      (fun i => m (palatiniSigma2 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (fun i => m (palatiniSigma3 i)),
    palatiniQuadLowCc_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (fun i => m (palatiniSigma4 i))]
  have hs2_0 : palatiniSigma2 (0 : Fin 4) = 2 := by decide
  have hs2_1 : palatiniSigma2 (1 : Fin 4) = 3 := by decide
  have hs2_2 : palatiniSigma2 (2 : Fin 4) = 1 := by decide
  have hs2_3 : palatiniSigma2 (3 : Fin 4) = 0 := by decide
  have hs3_0 : palatiniSigma3 (0 : Fin 4) = 2 := by decide
  have hs3_1 : palatiniSigma3 (1 : Fin 4) = 1 := by decide
  have hs3_2 : palatiniSigma3 (2 : Fin 4) = 3 := by decide
  have hs3_3 : palatiniSigma3 (3 : Fin 4) = 0 := by decide
  have hs4_0 : palatiniSigma4 (0 : Fin 4) = 3 := by decide
  have hs4_1 : palatiniSigma4 (1 : Fin 4) = 1 := by decide
  have hs4_2 : palatiniSigma4 (2 : Fin 4) = 2 := by decide
  have hs4_3 : palatiniSigma4 (3 : Fin 4) = 0 := by decide
  rw [hs2_0, hs2_1, hs2_2, hs2_3, hs3_0, hs3_1, hs3_2, hs3_3, hs4_0, hs4_1, hs4_2, hs4_3]
  rw [connectionDifferenceCovDerivOp_sub_eq
    (I := I) (M := M) g₀ g₁ g_bg x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))]
  have hsymm4 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) :=
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
  have hsymm7 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2)) :=
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g_bg g₀ x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)))
  simp only [map_add, map_sub, map_neg, add_apply,
    sub_apply, neg_apply]
  rw [← hsymm4, ← hsymm7]
  ring

private def deTurckTermCoeffDiffHalfCc (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀
    0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3 (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
    (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)

private def deTurckTermCoeffDiffCc (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0
    4 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg)
    + deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply) in
open DifferentialGeometry.Geometry.Metric (inverseMetricSharpFib_g0FlatCLM cotangentToDual_g0FlatCLM) in
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM) in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma metricComparisonEndomorphism_inner (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    g₀.inner x u (metricComparisonEndomorphism (I := I) g₁ g₀ x v) = g₁.inner x u v := by
  rw [metricComparisonEndomorphism_apply]
  rw [g₀.symm x u (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x v))]
  rw [inverseMetricSharpFib_inner (I := I) g₀ x (g0FlatCLM (I := I) g₁ x v) u]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x v) u =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₁ x v) u from rfl]
  rw [cotangentToDual_g0FlatCLM]
  rw [g₁.symm x v u]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniXdHalf_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
          Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg).toSection x
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 4 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
          (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
    rw [deTurckTermCoeffDiffHalfCc, OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
          (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x
        from rfl]
  rw [palatiniLow0_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
    (Function.update m 0
      (tangentLinearMapToModel
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀ x) (m 0)))]
  simp only [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), Function.update_self,
    tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [metricComparisonEndomorphismField_apply]
  exact metricComparisonEndomorphism_inner (I := I) (M := M) g₀ g₁ x
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma palatiniXd_unitModel_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → E) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x m =
      g₁.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) +
        g₁.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)) -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [deTurckTermCoeffDiffCc, Tensor.CovGrad.unitModel_add, add_apply]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [palatiniXdHalf_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
    (fun i => m ((Equiv.swap (0 : Fin 4) 1) i))]
  rw [palatiniXdHalf_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x m]
  rw [show (Equiv.swap (0 : Fin 4) 1) 0 = 1 from Equiv.swap_apply_left 0 1,
    show (Equiv.swap (0 : Fin 4) 1) 1 = 0 from Equiv.swap_apply_right 0 1,
    show (Equiv.swap (0 : Fin 4) 1) 2 = 2 from by decide,
    show (Equiv.swap (0 : Fin 4) 1) 3 = 3 from by decide]

private lemma palatiniCovDerivTerm_sub_add_sub_scalar (a b c d : ℝ) :
    (a - b) + (c - d) = (a + c) - (b + d) := by
  ring

private lemma palatiniCovDerivTerm_mul_sub_swap_scalar (a b c : ℝ) :
    a * (b - c) = b * a - c * a := by
  ring

private lemma palatiniCovDerivTerm_neg_sub_scalar (a b : ℝ) :
    -a - -b = -(a - b) := by
  ring

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem palatiniCovDerivTermDiff_eq_pairTrace
    (g₀ g_bg g₁ : SmoothRiemannianMetric I M) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀ =
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg))) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  have hsmul : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (((-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) D) =
      (-1 : ℝ) • ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) D) := by
    rw [show ((((-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x)) =
        (-1 : ℝ) • ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)))).toSection x) from by
      rw [SmoothCcTensor.toSection_smul]
      rfl]
    rfl
  rw [hsmul]
  beta_reduce
  rw [Tensor0SSpace.toModel_smul, smul_apply, smul_eq_mul]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x D v]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x)) D) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D -
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x) D from by
    rw [show ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x) =
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x -
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x from by
      rw [SmoothCcTensor.toSection_sub]; rfl]
    rfl]
  rw [Tensor0SSpace.toModel_sub, sub_apply]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x) D =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x D from rfl]
  rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀).toSection x) D =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) g₁ g₀ x D from rfl]
  rw [show (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace
    2 I x) =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFibFixedFrame (I := I) g₁ g_bg (smoothOrthoFrame (I := I) g₁ x) x from
        rfl]
  rw [show (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) g₁ g₀ x : Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2
    I x) =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFibFixedFrame (I := I) g₁ g₀ (smoothOrthoFrame (I := I) g₁ x) x from
        rfl]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel (I := I) g₁ g_bg (smoothOrthoFrame (I := I) g₁ x) x D v]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel (I := I) g₁ g₀ (smoothOrthoFrame (I := I) g₁ x) x D v]
  have hXval : ∀ a b : Fin (Module.finrank ℝ E),
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
        ![v 0, v 1,
          tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] =
      (g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
        g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) -
      (g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
        g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) := by
    intro a b
    rw [palatiniXd_unitModel_apply (I := I) (M := M) g₀ g₁ g_bg x
      (![v 0, v 1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₁ x b x)] : Fin 4 → E)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [map_sub, sub_apply, map_sub, sub_apply]
    exact palatiniCovDerivTerm_sub_add_sub_scalar _ _ _ _
  rw [show (∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
          ![v 0, v 1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
            ![v 0, v 1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x b x)] from Finset.sum_comm]
  rw [neg_one_mul, neg_one_mul, neg_one_mul]
  have hS : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)] *
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg) x
          ![v 0, v 1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
          g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) -
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) +
          g₁.inner x (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
            (smoothOrthoFrame (I := I) g₁ x a x)
            (smoothOrthoFrame (I := I) g₁ x b x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) *
          Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x a x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)]) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hXval a b]
    exact palatiniCovDerivTerm_mul_sub_swap_scalar _ _ _
  rw [hS]
  exact palatiniCovDerivTerm_neg_sub_scalar _ _

omit [I.Boundaryless] in
theorem cometricDoubleTrace_iteratedCovGrad_gridWindow (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s j
              (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ s)).toSection x) ≤
          C j * Sobolev.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 1) := by
  classical
  obtain ⟨S, hS_nn, hS⟩ := metricComparisonEndomorphismField_iteratedCovGrad_gridWindow (I := I) (M := M) g₀ hδ₀
  obtain ⟨c0, hc0_nn, hc0⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ (s + 2) s
    (cometricDoubleTraceField (I := I) g₀ s)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun j => diagonalGridGrowthFactor (E := E) j *
      (c0 0 * ∑ l ∈ Finset.range (j + 1), fr ^ (s + 1) * S l),
    fun j => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (mul_nonneg (hc0_nn 0) (Finset.sum_nonneg fun l _ =>
        mul_nonneg (by positivity) (hS_nn l))), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  have hsFlat : ∀ l : ℕ, l < j + 1 →
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (fr ^ (s + 1) * S l) * Sobolev.antidiagonalTupleGridWindow b (j + 1) := by
    intro l hl
    refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ (s + 1)
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁) l x) ?_
    rw [← hfr_def]
    have hins : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        Combinatorics.compositionGrid b l * S l :=
      hS g₁ T htie hδ_le hδ0 hbound l x
    calc fr ^ (s + 1) * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 l
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)
        ≤ fr ^ (s + 1) * (Combinatorics.compositionGrid b l * S l) :=
          mul_le_mul_of_nonneg_left hins (by positivity)
      _ ≤ fr ^ (s + 1) * (Sobolev.antidiagonalTupleGridWindow b (j + 1) * S l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (Sobolev.antidiagonalTupleGrid_le_window b hb hl) (hS_nn l)
      _ = (fr ^ (s + 1) * S l) * Sobolev.antidiagonalTupleGridWindow b (j + 1) := by
          ring
  rw [palatiniPureDT_eq_trace_fullRaised (I := I) (M := M) g₀ g₁ s]
  refine le_trans
    (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ j (s + 2) (s + 2) s
    (cometricDoubleTraceField (I := I) g₀ s)
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
      (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁)) x) ?_
  have hzero : ∀ i' ∈ Finset.range (j + 1), i' ≠ 0 →
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s i'
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) = 0 := by
    intro i' _ hi'0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi'0
    rw [iteratedCovGrad_positive_cometricDoubleTraceField_eq_zero (I := I) (M := M) g₀ s m]
    rw [palatiniRiemannianFiberNormSq_zero_toSection, zero_mul]
  have hsum_eq : (∑ i' ∈ Finset.range (j + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s i'
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) =
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s 0
            (cometricDoubleTraceField (I := I) g₀ s)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - 0),
          riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
                (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) := by
    refine Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega)) ?_
    intro i' hi' hi'0
    exact hzero i' hi' hi'0
  rw [hsum_eq]
  have hc0' : riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s 0
        (cometricDoubleTraceField (I := I) g₀ s)).toSection x) ≤ c0 0 := hc0 0 x
  have hsumS : (∑ l ∈ Finset.range (j + 1 - 0),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x)) ≤
      (∑ l ∈ Finset.range (j + 1), fr ^ (s + 1) * S l) *
        Sobolev.antidiagonalTupleGridWindow b (j + 1) := by
    rw [show j + 1 - 0 = j + 1 from rfl]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact hsFlat l (by omega)
  have hriemannianFiberNormSq_nn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) (s + 0) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) s 0
        (cometricDoubleTraceField (I := I) g₀ s)).toSection x) :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) (s + 0) x _
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - 0),
      riemannianFiberNormSq (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ (s + 2) (s + 2) l
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ (s + 1)
            (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₁))).toSection x) :=
    Finset.sum_nonneg fun l _ =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ (s + 2) ((s + 2) + l) x _
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hc0' hsumS hsum_nn (hc0_nn 0)) (operatorFieldApplicationGdiag_nonneg (E := E) j)) ?_
  rw [← mul_assoc, ← mul_assoc]
  rw [mul_assoc (diagonalGridGrowthFactor (E := E) j) (c0 0)]

omit [I.Boundaryless] in
theorem palatiniPairTraceOp_tgrid (g₀ : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T)
          δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + j) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 j
              (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C j * Sobolev.antidiagonalTupleGridWindow
            (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (j + 1) := by
  classical
  obtain ⟨C2, hC2_nn, hC2⟩ := cometricDoubleTrace_iteratedCovGrad_gridWindow (I := I) (M := M) g₀ 2 hδ₀
  obtain ⟨C4, hC4_nn, hC4⟩ := cometricDoubleTrace_iteratedCovGrad_gridWindow (I := I) (M := M) g₀ 4 hδ₀
  refine ⟨fun j => diagonalGridGrowthFactor (E := E) j * ∑ i' ∈ Finset.range (j + 1),
      C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * Sobolev.antidiagonalTupleGridWindowMulConst i' l,
    fun j => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hC2_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg (hC4_nn l)
          (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow b (j + 1) with hW_def
  have hW_nn : 0 ≤ W := Sobolev.antidiagonalTupleGridWindow_nonneg b hb (j + 1)
  rw [cometricDoublePairTraceCoefficient]
  refine le_trans
    (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ j 6 4 2
    (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2)
    (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4) x) ?_
  have hcell : ∀ i' ∈ Finset.range (j + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i'
            (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2)).toSection x) *
        ∑ l ∈ Finset.range (j + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l
              (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)).toSection x) ≤
      (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * Sobolev.antidiagonalTupleGridWindowMulConst i' l) * W := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i'
          (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2)).toSection x) ≤
        C2 i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) :=
      hC2 g₁ T htie hδ_le hδ0 hbound i' x
    have hA2 : (∑ l ∈ Finset.range (j + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l
            (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)).toSection x)) ≤
        ∑ l ∈ Finset.range (j + 1 - i'),
          C4 l * Sobolev.antidiagonalTupleGridWindow b (l + 1) :=
      Finset.sum_le_sum fun l _ => hC4 g₁ T htie hδ_le hδ0 hbound l x
    have hsum_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l
            (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)).toSection x) :=
      Finset.sum_nonneg fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 6 (4 + l) x _
    have hA1_rhs_nn : 0 ≤ C2 i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) :=
      mul_nonneg (hC2_nn i') (Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
    refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
    rw [Finset.mul_sum]
    rw [show (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
        C4 l * Sobolev.antidiagonalTupleGridWindowMulConst i' l) * W =
        ∑ l ∈ Finset.range (j + 1 - i'),
          (C2 i' * (C4 l * Sobolev.antidiagonalTupleGridWindowMulConst i' l)) * W from by
      rw [Finset.mul_sum, Finset.sum_mul]]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [Finset.mem_range] at hl
    have hpair : Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
        Sobolev.antidiagonalTupleGridWindow b (l + 1) ≤
        Sobolev.antidiagonalTupleGridWindowMulConst i' l *
          Sobolev.antidiagonalTupleGridWindow b (i' + l + 1) :=
      Sobolev.antidiagonalTupleGridWindow_mul_le b hb i' l
    have hmono : Sobolev.antidiagonalTupleGridWindow b (i' + l + 1) ≤ W := by
      rw [hW_def]
      exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
    calc C2 i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
          (C4 l * Sobolev.antidiagonalTupleGridWindow b (l + 1))
        = (C2 i' * C4 l) * (Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
            Sobolev.antidiagonalTupleGridWindow b (l + 1)) := by ring
      _ ≤ (C2 i' * C4 l) * (Sobolev.antidiagonalTupleGridWindowMulConst i' l *
            Sobolev.antidiagonalTupleGridWindow b (i' + l + 1)) := by
          refine mul_le_mul_of_nonneg_left hpair ?_
          exact mul_nonneg (hC2_nn i') (hC4_nn l)
      _ ≤ (C2 i' * C4 l) * (Sobolev.antidiagonalTupleGridWindowMulConst i' l * W) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC2_nn i') (hC4_nn l))
          exact mul_le_mul_of_nonneg_left hmono
            (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _)
      _ = (C2 i' * (C4 l * Sobolev.antidiagonalTupleGridWindowMulConst i' l)) * W := by
          ring
  calc diagonalGridGrowthFactor (E := E) j *
        ∑ i' ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 4 (2 + i') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i'
                (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 2)).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i'),
              riemannianFiberNormSq (I := I) (M := M) g₀ 6 (4 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 l
                  (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 4)).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) j *
          ∑ i' ∈ Finset.range (j + 1),
            (C2 i' * ∑ l ∈ Finset.range (j + 1 - i'),
              C4 l * Sobolev.antidiagonalTupleGridWindowMulConst i' l) * W :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (operatorFieldApplicationGdiag_nonneg (E := E) j)
    _ = _ := by
        rw [← Finset.sum_mul, ← mul_assoc]

omit [I.Boundaryless] in
private theorem palatiniQuadLow_movingOuter_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g₁)).toSection x) ≤
          C l * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨cAS, hcAS_nn, hcAS⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g_bg))
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), cAS i' * ∑ l' ∈ Finset.range (l + 1 - i'), CA l',
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hcAS_nn i')
        (Finset.sum_nonneg fun l' _ => hCA_nn l')), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
    Sobolev.antidiagonalTupleGridWindow_nonneg b hb (l + 2)
  rw [connectionDifferenceQuadraticLoweredCc]
  refine le_trans
    (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ l 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g_bg))
    (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) x) ?_
  have hcell : ∀ i' ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i'
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g_bg))).toSection x) *
        ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
              (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) ≤
      (cAS i' * ∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
        Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i'
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g_bg))).toSection x) ≤ cAS i' := hcAS i' x
    have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)) ≤
        (∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
          Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l' hl' => ?_
      rw [Finset.mem_range] at hl'
      rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ l' x]
      refine le_trans (hCA g₁ P htie hδ_le hδ0 hbound l' x) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCA_nn l')
      exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x) :=
      Finset.sum_nonneg fun l' _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + l') x _
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i'
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
                (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g_bg))).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
                (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)).toSection x)
        ≤ cAS i' * ((∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
            Sobolev.antidiagonalTupleGridWindow b (l + 2)) :=
          mul_le_mul hA1 hA2 hsum_nn (hcAS_nn i')
      _ = (cAS i' * ∑ l' ∈ Finset.range (l + 1 - i'), CA l') *
            Sobolev.antidiagonalTupleGridWindow b (l + 2) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

omit [I.Boundaryless] in
private theorem palatiniQuadLow_movingTerm_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨cL, hcL_nn, hcL⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 0 3
    (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun l => diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), (fr ^ 2 * CA i') *
        ∑ l' ∈ Finset.range (l + 1 - i'), cL l',
    fun l => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
      (Finset.sum_nonneg fun i' _ => mul_nonneg
        (mul_nonneg (by positivity) (hCA_nn i'))
        (Finset.sum_nonneg fun l' _ => hcL_nn l')), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  have hW_nn : (0 : ℝ) ≤ Sobolev.antidiagonalTupleGridWindow b (l + 2) :=
    Sobolev.antidiagonalTupleGridWindow_nonneg b hb (l + 2)
  rw [connectionDifferenceQuadraticLoweredCc]
  refine le_trans
    (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
    (I := I) (M := M) g₀ l 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁))
    (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg) x) ?_
  have hcell : ∀ i' ∈ Finset.range (l + 1),
      riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i'
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁))).toSection x) *
        ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
              (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) ≤
      ((fr ^ 2 * CA i') * ∑ l' ∈ Finset.range (l + 1 - i'), cL l') *
        Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i'
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (fr ^ 2 * CA i') * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
      refine le_trans (palatiniTermSlot2_riemannianFiberNormSq_le (I := I) (M := M) g₀ g₁ i' x) ?_
      rw [← hfr_def]
      have h2 := hCA g₁ P htie hδ_le hδ0 hbound i' x
      calc fr ^ 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i'
              (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          ≤ fr ^ 2 * (CA i' * ∑ k ∈ Finset.range (i' + 2),
              Combinatorics.compositionGrid b k) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (fr ^ 2 * CA i') * Sobolev.antidiagonalTupleGridWindow b (i' + 2) := by
            rw [show (∑ k ∈ Finset.range (i' + 2),
                Combinatorics.compositionGrid b k) =
                Sobolev.antidiagonalTupleGridWindow b (i' + 2) from rfl]
            ring
        _ ≤ (fr ^ 2 * CA i') * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by positivity) (hCA_nn i'))
            exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
    have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x)) ≤
        ∑ l' ∈ Finset.range (l + 1 - i'), cL l' :=
      Finset.sum_le_sum fun l' _ => hcL l' x
    have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x) :=
      Finset.sum_nonneg fun l' _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (3 + l') x _
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 3 (4 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 3 4 i'
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2
                (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ g₁))).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (3 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 l'
                (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)).toSection x)
        ≤ ((fr ^ 2 * CA i') * Sobolev.antidiagonalTupleGridWindow b (l + 2)) *
            ∑ l' ∈ Finset.range (l + 1 - i'), cL l' :=
          mul_le_mul hA1 hA2 hsum_nn
            (mul_nonneg (mul_nonneg (by positivity) (hCA_nn i')) hW_nn)
      _ = ((fr ^ 2 * CA i') * ∑ l' ∈ Finset.range (l + 1 - i'), cL l') *
            Sobolev.antidiagonalTupleGridWindow b (l + 2) := by ring
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
    (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
  rw [← Finset.sum_mul, ← mul_assoc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniCovDerivTerm_neg_one_normSq
    (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (A : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g r s j ((-1 : ℝ) • A)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g r s j A).toSection x) := by
  rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul]
  have hsec : (((-1 : ℝ) • CovariantGradient.iteratedCovGrad (I := I) g r s j A).toSection x) =
      (-1 : ℝ) • (CovariantGradient.iteratedCovGrad (I := I) g r s j A).toSection x := by
    rw [SmoothCcTensor.toSection_smul]
    rfl
  rw [hsec, neg_one_smul]
  exact DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_neg_fib (I := I) (M := M) g r (s + j) x _

private lemma palatiniCovDerivTerm_fourfold_scalar {z c w : ℝ}
    (h : z ≤ c * w) : 2 * z + 2 * z ≤ (4 * c) * w := by
  linarith

private lemma palatini_seven_term_binary_bound
    {z s1 s2 s3 s4 s5 a b c d e f g A B C D E F G W : ℝ}
    (h1 : z ≤ 2 * s1 + 2 * g) (h2 : s1 ≤ 2 * s2 + 2 * f)
    (h3 : s2 ≤ 2 * s3 + 2 * e) (h4 : s3 ≤ 2 * s4 + 2 * d)
    (h5 : s4 ≤ 2 * s5 + 2 * c) (h6 : s5 ≤ 2 * a + 2 * b)
    (ha : a ≤ A * W) (hb : b ≤ B * W) (hc : c ≤ C * W)
    (hd : d ≤ D * W) (he : e ≤ E * W) (hf : f ≤ F * W) (hg : g ≤ G * W) :
    z ≤ (64 * A + 64 * B + 32 * C + 16 * D + 8 * E + 4 * F + 2 * G) * W := by
  linarith

omit [I.Boundaryless] in
private theorem palatiniLow0_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨cF, hcF_nn, hcF⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 0 4
    (palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀)
  obtain ⟨cQ, hcQ_nn, hcQ⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 0 4
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)
  obtain ⟨CE, hCE_nn, hCE⟩ := palatiniQuadLow_movingOuter_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨CF, hCF_nn, hCF⟩ := palatiniQuadLow_movingTerm_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun l => 64 * cF l + 64 * cQ l + 32 * cQ l + 16 * cQ l + 8 * CE l +
      4 * CF l + 2 * CF l,
    fun l => by
      have h1 := hcF_nn l; have h2 := hcQ_nn l; have h3 := hCE_nn l; have h4 := hCF_nn l
      linarith only [h1, h2, h3, h4], ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow b (l + 2) with hW_def
  have hW1 : (1 : ℝ) ≤ W :=
    Sobolev.one_le_antidiagonalTupleGridWindow b hb (by omega)
  have hW_nn : (0 : ℝ) ≤ W := zero_le_one.trans hW1
  set A := (-1 : ℝ) • palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀ with hA_def
  set B := Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma2
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg) with hB_def
  set Cc := Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma3
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg) with hC_def
  set Dd := Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma4
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg) with hD_def
  set Ee := Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma2
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g₁) with hE_def
  set Ff := Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma3
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg) with hF_def
  set Gg := Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ palatiniSigma4
    (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g₁ g_bg) with hG_def
  have hlow : deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg = ((((A + B) - Cc) - Dd) - Ee)
    + Ff + Gg := by
    rw [deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc, hA_def, hB_def, hC_def, hD_def, hE_def, hF_def, hG_def]
  have hA' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l A).toSection x) ≤ cF l * W := by
    rw [hA_def, palatiniCovDerivTerm_neg_one_normSq]
    exact (hcF l x).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hW1 (hcF_nn l))
  have hddc : ∀ (σ : Equiv.Perm (Fin 4)) (Q : SmoothCcTensor g₀ 0 4),
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ Q)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l Q).toSection x) :=
    fun σ Q => Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g₀ σ Q l x
  have hQfix : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
        (connectionDifferenceQuadraticLoweredCc (I := I) (M := M) g₀ g_bg g_bg)).toSection x) ≤ cQ l * W := by
    exact (hcQ l x).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hW1 (hcQ_nn l))
  have hB' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l B).toSection x) ≤ cQ l * W := by
    rw [hB_def, hddc]; exact hQfix
  have hC' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l Cc).toSection x) ≤ cQ l * W := by
    rw [hC_def, hddc]; exact hQfix
  have hD' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l Dd).toSection x) ≤ cQ l * W := by
    rw [hD_def, hddc]; exact hQfix
  have hE' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l Ee).toSection x) ≤ CE l * W := by
    rw [hE_def, hddc]
    exact hCE g₁ P htie hδ_le hδ0 hbound l x
  have hF' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l Ff).toSection x) ≤ CF l * W := by
    rw [hF_def, hddc]
    exact hCF g₁ P htie hδ_le hδ0 hbound l x
  have hG' : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l Gg).toSection x) ≤ CF l * W := by
    rw [hG_def, hddc]
    exact hCF g₁ P htie hδ_le hδ0 hbound l x
  rw [hlow]
  have h1 := riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l
    (((((A + B) - Cc) - Dd) - Ee) + Ff) Gg x
  have h2 := riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l ((((A + B) - Cc) - Dd) - Ee) Ff x
  have h3 := riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l (((A + B) - Cc) - Dd) Ee x
  have h4 := riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l ((A + B) - Cc) Dd x
  have h5 := riemannianFiberNormSq_iteratedCovGrad_sub_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l (A + B) Cc x
  have h6 := riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l A B x
  exact palatini_seven_term_binary_bound h1 h2 h3 h4 h5 h6 hA' hB' hC' hD' hE' hF' hG'

omit [I.Boundaryless] in
private theorem palatiniXd_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ l, 0 ≤ C l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
          C l * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (l + 2) := by
  classical
  obtain ⟨CΛ, hCΛ_nn, hCΛ⟩ := palatiniLambdaSlotInsert3_gridWindow (I := I) (M := M) g₀
  obtain ⟨CL, hCL_nn, hCL⟩ := palatiniLow0_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  refine ⟨fun l => 4 * (diagonalGridGrowthFactor (E := E) l *
      ∑ i' ∈ Finset.range (l + 1), CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
        CL l' * Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1)),
    fun l => by
      have h : (0 : ℝ) ≤ diagonalGridGrowthFactor (E := E) l *
          ∑ i' ∈ Finset.range (l + 1), CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
            CL l' * Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1) :=
        mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) l)
          (Finset.sum_nonneg fun i' _ => mul_nonneg (hCΛ_nn i')
            (Finset.sum_nonneg fun l' _ => mul_nonneg (hCL_nn l')
              (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _)))
      exact mul_nonneg (by norm_num) h, ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow b (l + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Sobolev.antidiagonalTupleGridWindow_nonneg b hb (l + 2)
  have hhalf : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
        (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
      (diagonalGridGrowthFactor (E := E) l *
        ∑ i' ∈ Finset.range (l + 1), CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
          CL l' * Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1)) * W := by
    rw [deTurckTermCoeffDiffHalfCc]
    refine le_trans
      (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ l 0 4 4
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
        (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
      (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg) x) ?_
    have hcell : ∀ i' ∈ Finset.range (l + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
                (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) *
          ∑ l' ∈ Finset.range (l + 1 - i'),
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l'
                (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) ≤
        (CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
          CL l' * Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1)) * W := by
      intro i' hi'
      rw [Finset.mem_range] at hi'
      have hA1 : riemannianFiberNormSq (I := I) (M := M) g₀ 4 (4 + i') x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 4 4 i'
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 3
              (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))).toSection x) ≤
          CΛ i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) :=
        hCΛ g₁ P htie hδ_le hδ0 hbound i' x
      have hA2 : (∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l'
              (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x)) ≤
          ∑ l' ∈ Finset.range (l + 1 - i'),
            CL l' * Sobolev.antidiagonalTupleGridWindow b (l' + 2) :=
        Finset.sum_le_sum fun l' _ => hCL g₁ P htie hδ_le hδ0 hbound l' x
      have hsum_nn : (0 : ℝ) ≤ ∑ l' ∈ Finset.range (l + 1 - i'),
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l') x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l'
              (deTurckLieConnectionDifferenceDerivativeCovKernelDiffLoweredCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
        Finset.sum_nonneg fun l' _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (4 + l') x _
      have hA1_rhs_nn : (0 : ℝ) ≤ CΛ i' *
          Sobolev.antidiagonalTupleGridWindow b (i' + 1) :=
        mul_nonneg (hCΛ_nn i')
          (Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i' + 1))
      refine le_trans (mul_le_mul hA1 hA2 hsum_nn hA1_rhs_nn) ?_
      rw [Finset.mul_sum]
      rw [show (CΛ i' * ∑ l' ∈ Finset.range (l + 1 - i'),
          CL l' * Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1)) * W =
          ∑ l' ∈ Finset.range (l + 1 - i'),
            (CΛ i' * (CL l' *
              Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1))) * W from by
        rw [Finset.mul_sum, Finset.sum_mul]]
      refine Finset.sum_le_sum fun l' hl' => ?_
      rw [Finset.mem_range] at hl'
      have hpair : Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
          Sobolev.antidiagonalTupleGridWindow b (l' + 1 + 1) ≤
          Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1) *
            Sobolev.antidiagonalTupleGridWindow b (i' + (l' + 1) + 1) :=
        Sobolev.antidiagonalTupleGridWindow_mul_le b hb i' (l' + 1)
      have hmono : Sobolev.antidiagonalTupleGridWindow b (i' + (l' + 1) + 1) ≤ W := by
        rw [hW_def]
        exact Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
      calc CΛ i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
            (CL l' * Sobolev.antidiagonalTupleGridWindow b (l' + 2))
          = (CΛ i' * CL l') * (Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
              Sobolev.antidiagonalTupleGridWindow b (l' + 1 + 1)) := by
            rw [show l' + 2 = l' + 1 + 1 from rfl]
            exact mul_mul_mul_comm _ _ _ _
        _ ≤ (CΛ i' * CL l') *
              (Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1) *
                Sobolev.antidiagonalTupleGridWindow b (i' + (l' + 1) + 1)) := by
            refine mul_le_mul_of_nonneg_left hpair ?_
            exact mul_nonneg (hCΛ_nn i') (hCL_nn l')
        _ ≤ (CΛ i' * CL l') *
              (Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1) * W) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCΛ_nn i') (hCL_nn l'))
            exact mul_le_mul_of_nonneg_left hmono
              (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _)
        _ = (CΛ i' * (CL l' *
              Sobolev.antidiagonalTupleGridWindowMulConst i' (l' + 1))) * W := by
            simp only [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell)
      (operatorFieldApplicationGdiag_nonneg (E := E) l)) ?_
    rw [← Finset.sum_mul, ← mul_assoc]
  rw [deTurckTermCoeffDiffCc]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_add_le_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) g₀ 0 4 l
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
      (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg))
    (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg) x) ?_
  have hswap : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
          (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg))).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg)).toSection x) :=
    Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀
      (Equiv.swap (0 : Fin 4) 1) (deTurckTermCoeffDiffHalfCc (I := I) (M := M) g₀ g₁ g_bg) l x
  rw [hswap]
  exact palatiniCovDerivTerm_fourfold_scalar hhalf

omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma palatiniCovDerivTerm_slotTower_le
    (g : SmoothRiemannianMetric I M) (X : SmoothCcTensor g 0 4) (l : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 2 6 l
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 X))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (4 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 4 l X).toSection x)) := by
  have hperm := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 X)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 X))
    (fun y d => by
      rw [Tensor.rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) l x
  rw [hperm]
  exact (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g 1 5
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 1 X) l x).trans
    (mul_le_mul_of_nonneg_left
      (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g 0 4 X l x)
      (Nat.cast_nonneg _))

private lemma palatiniCovDerivTerm_scalarGrid_le
    (b p q CP CX : ℕ → ℝ)
    (hb : ∀ l, 0 ≤ b l) (hq : ∀ l, 0 ≤ q l)
    (hCP : ∀ l, 0 ≤ CP l) (hCX : ∀ l, 0 ≤ CX l)
    (hp_bound : ∀ l, p l ≤ CP l * Sobolev.antidiagonalTupleGridWindow b (l + 1))
    (hq_bound : ∀ l, q l ≤ CX l * Sobolev.antidiagonalTupleGridWindow b (l + 2))
    (i : ℕ) :
    (∑ i' ∈ Finset.range (i + 1), p i' * ∑ l ∈ Finset.range (i + 1 - i'), q l) ≤
      (∑ i' ∈ Finset.range (i + 1), CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        CX l * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) *
          Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
  classical
  have hcell : ∀ i' ∈ Finset.range (i + 1),
      p i' * (∑ l ∈ Finset.range (i + 1 - i'), q l) ≤
        (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          CX l * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) *
            Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
    intro i' hi'
    rw [Finset.mem_range] at hi'
    calc
      p i' * (∑ l ∈ Finset.range (i + 1 - i'), q l) =
          ∑ l ∈ Finset.range (i + 1 - i'), p i' * q l := by
            rw [Finset.mul_sum]
      _ ≤ ∑ l ∈ Finset.range (i + 1 - i'),
          (CP i' * (CX l * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1))) *
            Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
        refine Finset.sum_le_sum fun l hl => ?_
        rw [Finset.mem_range] at hl
        have hpair := Sobolev.antidiagonalTupleGridWindow_mul_le b hb i' (l + 1)
        have hmono : Sobolev.antidiagonalTupleGridWindow b (i' + (l + 1) + 1) ≤
            Sobolev.antidiagonalTupleGridWindow b (i + 2) :=
          Sobolev.antidiagonalTupleGridWindow_mono b hb (by omega)
        calc
          p i' * q l ≤
              (CP i' * Sobolev.antidiagonalTupleGridWindow b (i' + 1)) *
                (CX l * Sobolev.antidiagonalTupleGridWindow b (l + 2)) :=
            mul_le_mul (hp_bound i') (hq_bound l) (hq l)
              (mul_nonneg (hCP i')
                (Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i' + 1)))
          _ = (CP i' * CX l) *
              (Sobolev.antidiagonalTupleGridWindow b (i' + 1) *
                Sobolev.antidiagonalTupleGridWindow b (l + 1 + 1)) :=
            mul_mul_mul_comm _ _ _ _
          _ ≤ (CP i' * CX l) *
              (Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1) *
                Sobolev.antidiagonalTupleGridWindow b (i + 2)) :=
            mul_le_mul_of_nonneg_left
              (hpair.trans (mul_le_mul_of_nonneg_left hmono
                (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _)))
              (mul_nonneg (hCP i') (hCX l))
          _ = (CP i' * (CX l *
              Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1))) *
                Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
            simp only [mul_assoc]
      _ = (CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
          CX l * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1)) *
            Sobolev.antidiagonalTupleGridWindow b (i + 2) := by
        rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum hcell

omit [I.Boundaryless] in
theorem palatiniCovDerivTermDiff_pointwise_gridWindow (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P)
          δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
                deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
          C i * Sobolev.antidiagonalTupleGridWindow
            (fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)) (i + 2) := by
  classical
  obtain ⟨CP, hCP_nn, hCP⟩ := palatiniPairTraceOp_tgrid (I := I) (M := M) g₀ hδ₀
  obtain ⟨CX, hCX_nn, hCX⟩ := palatiniXd_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  have hfr_nn : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun i => diagonalGridGrowthFactor (E := E) i *
      ∑ i' ∈ Finset.range (i + 1), CP i' * ∑ l ∈ Finset.range (i + 1 - i'),
        (fr * (fr * CX l)) * Sobolev.antidiagonalTupleGridWindowMulConst i' (l + 1),
    fun i => mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) i)
      (Finset.sum_nonneg fun i' _ => mul_nonneg (hCP_nn i')
        (Finset.sum_nonneg fun l _ => mul_nonneg
          (mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l)))
          (Sobolev.antidiagonalTupleGridWindowMulConst_nonneg _ _))), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun l' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x) with hb_def
  have hb : ∀ l', 0 ≤ b l' :=
    fun l' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
  set W : ℝ := Sobolev.antidiagonalTupleGridWindow b (i + 2) with hW_def
  have hW_nn : (0 : ℝ) ≤ W := Sobolev.antidiagonalTupleGridWindow_nonneg b hb (i + 2)
  let X : SmoothCcTensor g₀ 0 4 := deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg
  let T : SmoothCcTensor g₀ 2 6 :=
    Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X)
  let A : SmoothCcTensor g₀ 6 2 := cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁
  have hWtower : ∀ l,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l T).toSection x) ≤
      (fr * (fr * CX l)) * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
    intro l
    calc
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l T).toSection x) ≤
          fr * (fr * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l X).toSection x)) :=
        palatiniCovDerivTerm_slotTower_le (I := I) (M := M) g₀ X l x
      _ ≤ fr * (fr * (CX l * Sobolev.antidiagonalTupleGridWindow b (l + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hCX g₁ P htie hδ_le hδ0 hbound l x) hfr_nn) hfr_nn
      _ = (fr * (fr * CX l)) * Sobolev.antidiagonalTupleGridWindow b (l + 2) := by
        simp only [mul_assoc]
  have hlift : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 A T)).toSection x) := by
    rw [palatiniCovDerivTermDiff_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁]
    exact palatiniCovDerivTerm_neg_one_normSq (I := I) (M := M) g₀ 2 2 i
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 A T) x
  rw [hlift]
  refine le_trans
    (DifferentialGeometry.Analysis.Spectral.riemannianFiberNormSq_iteratedCovGrad_operatorFieldComposition_diagonalProductGrid_rankLeft_le
      (I := I) (M := M) g₀ i 2 6 2 A T x) ?_
  have hgrid := palatiniCovDerivTerm_scalarGrid_le b
    (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 6 (2 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 6 2 l A).toSection x))
    (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 2 (6 + l) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 l T).toSection x))
    CP (fun l => fr * (fr * CX l)) hb
    (fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 2 (6 + l) x _)
    hCP_nn (fun l => mul_nonneg hfr_nn (mul_nonneg hfr_nn (hCX_nn l)))
    (fun l => hCP g₁ P htie hδ_le hδ0 hbound l x) hWtower i
  refine le_trans (mul_le_mul_of_nonneg_left hgrid
    (operatorFieldApplicationGdiag_nonneg (E := E) i)) ?_
  rw [← mul_assoc]

theorem exists_deTurckLieCovariantDerivativeTerm_backgroundDifference_perOrder_l2_tameEnvelope
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
                deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  classical
  set δ₁ : ℝ := max δ₀ 0 with hδ₁_def
  have hδ₁_lt : δ₁ < 1 := max_lt hδ₀ one_pos
  obtain ⟨C, hC_nn, hpt⟩ := palatiniCovDerivTermDiff_pointwise_gridWindow (I := I) (M := M)
    g₀ g_bg hδ₁_lt
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    exists_l2JetWindow_of_pointwise_gridWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 2), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hwin_nn : (0 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by positivity
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := metricCauchySchwarzBound_nonneg (I := I) (M := M) g₀ x₀ P hδ
    have hδ_le' : δ ≤ δ₁ := le_trans hδ_le (le_max_left _ _)
    exact hKg P hPball 2 2 i
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)
      (C i) (hC_nn i)
      (fun x => hpt g₁ P htie hδ_le' hδ0 hδ i x)
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀)‖ = 0 :=
      SmoothCcTensor.norm_eq_zero_of_isEmpty (I := I) (M := M) g₀ 2 (2 + i) _
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 2), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg fun k _ => hKg_nn k)
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hK_nn hwin_nn

theorem exists_deTurckLieCovariantDerivativeTerm_backgroundDifference_l2JetWindow
    (g₀ g_bg : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (T : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤ R) →
        ∀ i : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g_bg
              - deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 2),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ^ 2) := by
  classical
  obtain ⟨K, hK_nn, hK⟩ :=
    exists_deTurckLieCovariantDerivativeTerm_backgroundDifference_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ g_bg a ha_super hR hδ₀
  refine ⟨K, hK_nn, ?_⟩
  intro T δ hδ_le hδ hδZ hball i s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner y v w =
        g₀.inner y v w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s) y v w :=
    fun y v w => metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hs_mem y v w
  obtain ⟨hs0, hs1⟩ := hs
  have habs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs0]
    exact hs1
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T 0 s)) δ := by
    intro y v w
    have hraw := convexPerturbation_gFibreOpBound_abs (I := I) g₀ T 0 hδ hδZ s y v w
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
      ring
    rwa [heq] at hraw
  have hcP : convexPerturbation (I := I) g₀ T 0 s = s • T := by
    rw [convexPerturbation, smul_zero, zero_add]
  have hPball : ∀ j : ℕ, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j (convexPerturbation (I := I) g₀ T 0 s)‖ ≤ R := by
    intro j hj
    rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ ≤
        1 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T‖ := one_mul _
      _ ≤ R := hball j hj
  refine le_trans (hK (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
    (convexPerturbation (I := I) g₀ T 0 s) hδ_le hδP htie hPball i) ?_
  refine mul_le_mul_of_nonneg_left ?_ (hK_nn i)
  refine add_le_add le_rfl ?_
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [hcP, DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  have h1 : |s| ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg s) zero_le_one).2 habs
  exact mul_le_of_le_one_left (sq_nonneg _) h1

def deTurckLieCovariantDerivativeDecompositionPairTraceFamily (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (ε : Fin 3 → ℝ) (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  s • ∑ i : Fin 3, ε i • ((1 / 2 : ℝ) •
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              ((q i).trans (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T))))
      + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
              (((q i).trans (Equiv.swap (0 : Fin 4) 1)).trans
                (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
              (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T))))))

def deTurckLieBackgroundDifferencePermutations : Fin 3 → Equiv.Perm (Fin 4) :=
  ![palatiniSigma2, palatiniSigma3, palatiniSigma4]

def deTurckLieBackgroundDifferenceLoweredCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  (-1 : ℝ) • palatiniFixLoweredCc (I := I) (M := M) g₀ g_bg g₀
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 0)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 1)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 2)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 0)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁))
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 1)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 2)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieBackgroundDifferenceLoweredCoefficient_sub
    (g₀ gT gU g_bg : SmoothRiemannianMetric I M) :
    deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g₀ gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g₀ gU g_bg =
      (-1 : ℝ) • Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 0)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ g_bg)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gT -
            Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gU))
      + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 1)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gU)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg))
      + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (deTurckLieBackgroundDifferencePermutations 2)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g₀ gU)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g_bg)) := by
  rw [deTurckLieBackgroundDifferenceLoweredCoefficient, deTurckLieBackgroundDifferenceLoweredCoefficient]
  simp only [OperatorField.ccOperatorFieldComp_sub_right, OperatorField.operatorFieldComposition_sub_left, domDomCongrSection_sub]
  module

def deTurckLieBackgroundDifferenceCoefficient (g₀ g₁ g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  let half := OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 4 4
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 3
      (metricComparisonEndomorphismField (I := I) (M := M) g₁ g₀))
    (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g_bg)
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1) half + half

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieBackgroundDifferenceCoefficient_eq_canonical
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      deTurckTermCoeffDiffCc (I := I) (M := M) g₀ g₁ g_bg := by
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq
    (g₀ g_bg g₁ : SmoothRiemannianMetric I M) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g₀ =
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g₀ g₁ g_bg))) := by
  rw [cometricDoublePairTraceCoefficient, deTurckLieCovariantDerivativePairTracePermutation, deTurckLieBackgroundDifferenceCoefficient_eq_canonical]
  exact palatiniCovDerivTermDiff_eq_pairTrace (I := I) (M := M) g₀ g_bg g₁




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
