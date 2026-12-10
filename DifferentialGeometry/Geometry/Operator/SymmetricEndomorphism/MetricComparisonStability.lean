module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField.SymmetricPerturbationBound
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem sharp_eq_slot0
    (g gm : SmoothRiemannianMetric I M) :
    sharpFlatEndoCc (I := I) g gm =
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
        (metricComparisonEndomorphismField (I := I) (M := M) g gm) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply cotangentToDualLinear_injective (I := I) (x := x)
  apply LinearMap.ext
  intro w
  rw [cotangentToDualLinear_apply, cotangentToDualLinear_apply]
  rw [show (show TensorField.Tensor0SSpace 1 I x →L[ℝ] TensorField.Tensor0SSpace 1 I x from
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) om =
      TensorField.SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 1 0 x
        (metricComparisonEndomorphism (I := I) g gm x) om from rfl]
  rw [Tensor.CovGrad.OperatorField.Calculus.cotangent_slot_apply (I := I) (M := M) x
    (metricComparisonEndomorphism (I := I) g gm x) om w]
  rw [show (show TensorField.Tensor0SSpace 1 I x →L[ℝ] TensorField.Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g gm).toSection x) om =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x
        (inverseMetricSharpFib (I := I) gm x om) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [show cotangentToDual (I := I) om
      (metricComparisonEndomorphism (I := I) g gm x w) =
      gm.inner x (inverseMetricSharpFib (I := I) gm x om)
        (metricComparisonEndomorphism (I := I) g gm x w) from by
    rw [← cotangentToDualLinear_apply]
    exact (inverseMetricSharpFib_inner (I := I) gm x om
      (metricComparisonEndomorphism (I := I) g gm x w)).symm]
  rw [show metricComparisonEndomorphism (I := I) g gm x w =
      inverseMetricSharpFib (I := I) gm x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w) by
    rw [metricComparisonEndomorphism_apply]]
  rw [gm.symm x (inverseMetricSharpFib (I := I) gm x om)
    (inverseMetricSharpFib (I := I) gm x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w))]
  rw [inverseMetricSharpFib_inner (I := I) gm x
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
    (inverseMetricSharpFib (I := I) gm x om)]
  rw [cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [g.symm x w (inverseMetricSharpFib (I := I) gm x om)]

theorem sharp_h2_low
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) δ),
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gm) ≤
        K * (1 + covariantJetNormSq (I := I) (M := M) g 2 P) := by
  classical
  let Λ₀ : ℝ := (Module.finrank ℝ E : ℝ) * δ₀
  have hΛ₀0 : 0 ≤ Λ₀ :=
    mul_nonneg (Nat.cast_nonneg _) hδ₀0
  obtain ⟨Λ, Flow, hΛ, hFlow0, hFlow⟩ :=
    DeTurckVectorField.sharpFlatEndoCc_lowOrder_jetL2_radiusFree
      (I := I) (M := M) g
        (2 * Module.finrank ℝ E + 10) hδ₀ hΛ₀0
  refine ⟨Flow 2, hFlow0 2, ?_⟩
  intro gm P hP htie δ hδ_le hδ0 hδ
  have hsymm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P = P :=
    ccTensor02Symm_eq_self (I := I) (M := M) g P hP
  have hsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (P.toSection x) ≤ Λ₀ ^ 2 := by
    intro x
    rw [← hsymm]
    exact Analysis.FunctionalAnalysis.TensorField.riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
      (I := I) (M := M) g hδ₀0 P hδ_le hδ0 hδ x
  simpa only [covariantJetNormSq, Nat.reduceAdd] using
    (hFlow gm P htie hδ_le hδ0 hδ hsup).2 2 (by omega)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem raise_rev
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g T y v w) :
    symmRaiseEndo (I := I) (M := M) g T =
      metricComparisonDifferenceEndomorphismField (I := I) gm g := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply (DifferentialGeometry.Geometry.Metric.metricFlatMap (I := I) g x).injective
  ext w
  rw [DifferentialGeometry.Geometry.Metric.metricFlatMap_apply, DifferentialGeometry.Geometry.Metric.metricFlatMap_apply]
  rw [symmRaiseEndo_apply, inner_symmRaiseEndo]
  rw [show metricComparisonDifferenceEndomorphismField (I := I) gm g x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) gm g x from rfl]
  rw [DifferentialGeometry.Geometry.Metric.inner_g1_metricComparisonDifferenceEndomorphism (I := I) gm g x v w]
  rw [htie x v w]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem raise_cancel
    (a b : SmoothRiemannianMetric I M) (x : M) :
    (metricComparisonEndomorphism (I := I) a b x).comp
        (metricComparisonEndomorphism (I := I) b a x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    metricComparisonEndomorphism_apply, metricComparisonEndomorphism_apply]
  rw [DifferentialGeometry.Geometry.Metric.g0FlatCLM_inverseMetricSharpFib (I := I) a x
    (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) b x v)]
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM (I := I) b x v]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
private theorem raise_pair
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g U y v w)
    (x : M) :
    metricComparisonEndomorphism (I := I) g gT x -
        metricComparisonEndomorphism (I := I) g gU x =
      -((metricComparisonEndomorphism (I := I) g gT x).comp
        ((symmRaiseEndo (I := I) (M := M) g (T - U) x).comp
          (metricComparisonEndomorphism (I := I) g gU x))) := by
  let FT := metricComparisonEndomorphism (I := I) g gT x
  let FU := metricComparisonEndomorphism (I := I) g gU x
  let RT := metricComparisonEndomorphism (I := I) gT g x
  let RU := metricComparisonEndomorphism (I := I) gU g x
  let PT := symmRaiseEndo (I := I) (M := M) g T x
  let PU := symmRaiseEndo (I := I) (M := M) g U x
  let P := symmRaiseEndo (I := I) (M := M) g (T - U) x
  have hRT : RT = PT + 1 := by
    apply ContinuousLinearMap.ext
    intro v
    have hr := congrArg (fun F => F x)
      (raise_rev (I := I) (M := M) g gT T hTtie)
    have hv := congrArg (fun L => L v) hr
    change metricComparisonEndomorphism (I := I) gT g x v = PT v + v
    rw [metricComparisonEndomorphism_eq_diff_add_id]
    exact congrArg (fun z => z + v) hv.symm
  have hRU : RU = PU + 1 := by
    apply ContinuousLinearMap.ext
    intro v
    have hr := congrArg (fun F => F x)
      (raise_rev (I := I) (M := M) g gU U hUtie)
    have hv := congrArg (fun L => L v) hr
    change metricComparisonEndomorphism (I := I) gU g x v = PU v + v
    rw [metricComparisonEndomorphism_eq_diff_add_id]
    exact congrArg (fun z => z + v) hv.symm
  have hP : P = PT - PU := by
    have hs :
        symmRaiseEndo (I := I) (M := M) g (T - U) =
          symmRaiseEndo (I := I) (M := M) g T -
            symmRaiseEndo (I := I) (M := M) g U := by
      calc
        symmRaiseEndo (I := I) (M := M) g (T - U) =
            symmRaiseEndo (I := I) (M := M) g (T + (-1 : ℝ) • U) := by
              rw [neg_one_smul, sub_eq_add_neg]
        _ = symmRaiseEndo (I := I) (M := M) g T +
              symmRaiseEndo (I := I) (M := M) g ((-1 : ℝ) • U) := by
                rw [symmRaiseEndo_add]
        _ = symmRaiseEndo (I := I) (M := M) g T +
              (-1 : ℝ) • symmRaiseEndo (I := I) (M := M) g U := by
                rw [symmRaiseEndo_smul]
        _ = symmRaiseEndo (I := I) (M := M) g T -
              symmRaiseEndo (I := I) (M := M) g U := by
                simpa only [sub_eq_add_neg] using
                  congrArg
                    (fun z => symmRaiseEndo (I := I) (M := M) g T + z)
                    (neg_one_smul ℝ
                      (symmRaiseEndo (I := I) (M := M) g U))
    exact congrArg (fun F => F x) hs
  have hFTC : FT * RT = 1 := by
    simpa only [FT, RT, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      raise_cancel (I := I) (M := M) g gT x
  have hUCF : RU * FU = 1 := by
    simpa only [RU, FU, ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
      raise_cancel (I := I) (M := M) gU g x
  change FT - FU = -(FT.comp (P.comp FU))
  rw [show FT.comp (P.comp FU) = FT * P * FU by
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]]
  calc
    FT - FU = FT * (RU * FU) - (FT * RT) * FU := by
      rw [hUCF, hFTC, mul_one, one_mul]
    _ = FT * (RU - RT) * FU := by noncomm_ring
    _ = -(FT * P * FU) := by
      rw [hRT, hRU, hP]
      noncomm_ring

private noncomputable def perturb0
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 1 1 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
    (symmRaiseEndo (I := I) (M := M) g T)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
private theorem sharp_pair
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (y : M) (v w : TangentSpace I y),
      gT.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g T y v w)
    (hUtie : ∀ (y : M) (v w : TangentSpace I y),
      gU.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g U y v w) :
    sharpFlatEndoCc (I := I) g gT -
        sharpFlatEndoCc (I := I) g gU =
      -OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 1
        (sharpFlatEndoCc (I := I) g gU)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 1
          (perturb0 (I := I) (M := M) g (T - U))
          (sharpFlatEndoCc (I := I) g gT)) := by
  rw [sharp_eq_slot0 (I := I) (M := M) g gT,
    sharp_eq_slot0 (I := I) (M := M) g gU,
    ← slotInsertEndoCc_sub]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_neg]
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply]
  rw [OperatorField.operatorFieldComposition_toSection, OperatorField.operatorFieldComposition_toSection]
  simp only [perturb0, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection,
    metricComparisonEndomorphismField_apply]
  rw [Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp, Tensor.CovGrad.OperatorField.Calculus.slotInsertFib_comp]
  rw [ContMDiffSection.coe_sub, Pi.sub_apply]
  have hinv :
      metricComparisonDifferenceEndomorphismField (I := I) g gT x -
          metricComparisonDifferenceEndomorphismField (I := I) g gU x =
        metricComparisonEndomorphism (I := I) g gT x -
          metricComparisonEndomorphism (I := I) g gU x := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sub_apply,
      metricComparisonEndomorphism_eq_diff_add_id]
    abel
  rw [show metricComparisonEndomorphismField (I := I) (M := M) g gT x -
        metricComparisonEndomorphismField (I := I) (M := M) g gU x =
      metricComparisonDifferenceEndomorphismField (I := I) g gT x -
        metricComparisonDifferenceEndomorphismField (I := I) g gU x by
    apply ContinuousLinearMap.ext
    intro v
    rw [metricComparisonEndomorphismField_apply, metricComparisonEndomorphismField_apply]
    simp only [metricComparisonEndomorphism_eq_diff_add_id,
      sub_apply]
    abel]
  rw [hinv]
  rw [raise_pair (I := I) (M := M) g gT gU T U hTtie hUtie x]
  rw [show -((metricComparisonEndomorphism (I := I) g gT x).comp
        ((symmRaiseEndo (I := I) (M := M) g (T - U) x).comp
          (metricComparisonEndomorphism (I := I) g gU x))) =
      (-1 : ℝ) • ((metricComparisonEndomorphism (I := I) g gT x).comp
        ((symmRaiseEndo (I := I) (M := M) g (T - U) x).comp
          (metricComparisonEndomorphism (I := I) g gU x))) by rw [neg_one_smul],
    TensorField.slotInsertEndoFib_smul_left, neg_one_smul]
  rw [ContinuousLinearMap.comp_assoc]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem perturb_h2_eq
    (g : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 0 2)
    (hD : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D = D) :
    covariantJetNormSq (I := I) (M := M) g 2
        (perturb0 (I := I) (M := M) g D) =
      covariantJetNormSq (I := I) (M := M) g 2 D := by
  rw [show perturb0 (I := I) (M := M) g D =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
          (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)) by
    simpa only [perturb0] using
      insert_symmRaise_eq (I := I) (M := M) g D]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D))) =
      covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
          (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)) := by
        unfold covariantJetNormSq
        apply Finset.sum_congr rfl
        intro q _
        rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)) q]
    _ = covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D) :=
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
        (Equiv.swap (0 : Fin 2) 1)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g D)
    _ = covariantJetNormSq (I := I) (M := M) g 2 D := by rw [hD]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_neg1
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (-S) =
      covariantJetNormSq (I := I) (M := M) g m S := by
  simpa only [neg_one_smul, neg_one_sq, one_mul] using
    covariantJetNormSq_smul (I := I) (M := M) g m (-1 : ℝ) S

private theorem app_h2_mul
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Phi : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        covariantJetNormSq (I := I) (M := M) g 2
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Phi W) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 Phi *
            covariantJetNormSq (I := I) (M := M) g 2 W := by
  obtain ⟨C0, hC0, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g p r c
  refine ⟨C0 ^ 2, sq_nonneg _, ?_⟩
  intro Phi W
  have hPhi0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 Phi :=
    covariantJetNormSq_nonneg (I := I) (M := M) g Phi
  have hW0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 W :=
    covariantJetNormSq_nonneg (I := I) (M := M) g W
  have hsPhi :
      Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 Phi) ^ 2 =
        covariantJetNormSq (I := I) (M := M) g 2 Phi :=
    Real.sq_sqrt hPhi0
  have hsW :
      Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 W) ^ 2 =
        covariantJetNormSq (I := I) (M := M) g 2 W :=
    Real.sq_sqrt hW0
  have h := happ Phi W
    (Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 Phi))
    (Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 W))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by exact le_of_eq hsPhi.symm)
    (by exact le_of_eq hsW.symm)
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Phi W) ≤
      (C0 *
        Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 Phi) *
        Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 W)) ^ 2 := by
      simpa only [covariantJetNormSq] using h
    _ = C0 ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 Phi *
        covariantJetNormSq (I := I) (M := M) g 2 W := by
      rw [mul_pow, mul_pow, hsPhi, hsW]

theorem sharp_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU),
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT -
            sharpFlatEndoCc (I := I) g gU) ≤
        (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (T - U)‖) ^ 2 := by
  obtain ⟨Ks, hKs, hsharp⟩ :=
    sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    app_h2_mul (I := I) (M := M) hDim g 1 1 1
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let ρ : ℝ := 1
  let S0 : ℝ := Ks * (1 + Ch ^ 2)
  let C : ℝ := Ca * S0 * Ch
  have hρ : 0 < ρ := by norm_num [ρ]
  have hS0 : 0 ≤ S0 :=
    mul_nonneg hKs (add_nonneg (by norm_num) (sq_nonneg Ch))
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hCa hS0) hCh
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU hTHs hUHs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let X : SmoothCcTensor g 1 1 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 1
      (perturb0 (I := I) (M := M) g (T - U))
      (sharpFlatEndoCc (I := I) g gT)
  let Y : SmoothCcTensor g 1 1 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 1
      (sharpFlatEndoCc (I := I) g gU) X
  have hN : 0 ≤ N := norm_nonneg _
  have hT2 :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ch ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * ρ) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs hCh) 2
      _ = Ch ^ 2 := by simp only [ρ, mul_one]
  have hU2 :
      covariantJetNormSq (I := I) (M := M) g 2 U ≤ Ch ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 U ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) U‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs U
      _ ≤ (Ch * ρ) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hUHs hCh) 2
      _ = Ch ^ 2 := by simp only [ρ, mul_one]
  have hST :
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT) ≤ S0 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT) ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 T) :=
          hsharp gT T hT hTtie hδT_le hδT0 hδT
      _ ≤ S0 := by
        dsimp only [S0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hT2) hKs
  have hSU :
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gU) ≤ S0 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gU) ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 U) :=
          hsharp gU U hU hUtie hδU_le hδU0 hδU
      _ ≤ S0 := by
        dsimp only [S0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hU2) hKs
  have hDsymm :
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub, ccTensor02Symm_eq_self (I := I) (M := M) g T hT,
      ccTensor02Symm_eq_self (I := I) (M := M) g U hU]
  have hD2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
        (Ch * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
  have hP :
      covariantJetNormSq (I := I) (M := M) g 2
          (perturb0 (I := I) (M := M) g (T - U)) ≤
        (Ch * N) ^ 2 := by
    rw [perturb_h2_eq (I := I) (M := M) g (T - U) hDsymm]
    exact hD2
  have hX :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        Ca * (Ch * N) ^ 2 * S0 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2
              (perturb0 (I := I) (M := M) g (T - U)) *
            covariantJetNormSq (I := I) (M := M) g 2
              (sharpFlatEndoCc (I := I) g gT) := by
        simpa only [X] using happ
          (perturb0 (I := I) (M := M) g (T - U))
          (sharpFlatEndoCc (I := I) g gT)
      _ ≤ Ca * (Ch * N) ^ 2 * S0 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hP hCa) hST
          (covariantJetNormSq_nonneg (I := I) (M := M) g
            (sharpFlatEndoCc (I := I) g gT))
          (mul_nonneg hCa (sq_nonneg (Ch * N)))
  have hY :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤ (C * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2
              (sharpFlatEndoCc (I := I) g gU) *
            covariantJetNormSq (I := I) (M := M) g 2 X := by
        simpa only [Y] using happ
          (sharpFlatEndoCc (I := I) g gU) X
      _ ≤ Ca * S0 * (Ca * (Ch * N) ^ 2 * S0) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hSU hCa) hX
          (covariantJetNormSq_nonneg (I := I) (M := M) g X)
          (mul_nonneg hCa hS0)
      _ = (C * N) ^ 2 := by
        simp only [C]
        ring
  rw [sharp_pair (I := I) (M := M) g gT gU T U hTtie hUtie,
    jet_neg1 (I := I) (M := M) g 2]
  exact hY

theorem exists_sharpFlatEndoCc_pairing_second_order_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ S C : ℝ, 0 < ρ ∧ 0 ≤ S ∧ 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU),
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT) ≤ S ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gU) ≤ S ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT -
            sharpFlatEndoCc (I := I) g gU) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨ρs, Cs, hρs, hCs, hsharpPair⟩ :=
    sharp_pair_h2 (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ks, hKs, hsharpBdd⟩ :=
    sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let ρ : ℝ := min ρs 1
  let S0 : ℝ := Ks * (1 + Ch ^ 2)
  let S : ℝ := Real.sqrt S0
  have hρ : 0 < ρ := lt_min hρs (by norm_num)
  have hS0 : 0 ≤ S0 :=
    mul_nonneg hKs (add_nonneg (by norm_num) (sq_nonneg Ch))
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = S0 := by
    simpa only [S] using Real.sq_sqrt hS0
  refine ⟨ρ, S, Cs, hρ, hS, hCs, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU hTHs hUHs
  have hTHss : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρs := hTHs.trans (min_le_left _ _)
  have hUHss : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρs := hUHs.trans (min_le_left _ _)
  have hTHs1 : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ 1 := hTHs.trans (min_le_right _ _)
  have hUHs1 : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ 1 := hUHs.trans (min_le_right _ _)
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ch ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * 1) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs1 hCh) 2
      _ = Ch ^ 2 := by rw [mul_one]
  have hU2 : covariantJetNormSq (I := I) (M := M) g 2 U ≤ Ch ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 U ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) U‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs U
      _ ≤ (Ch * 1) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hUHs1 hCh) 2
      _ = Ch ^ 2 := by rw [mul_one]
  have hST : covariantJetNormSq (I := I) (M := M) g 2
      (sharpFlatEndoCc (I := I) g gT) ≤ S ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT) ≤
          Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 T) :=
        hsharpBdd gT T hT hTtie hδT_le hδT0 hδT
      _ ≤ S0 := by
        dsimp only [S0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hT2) hKs
      _ = S ^ 2 := hSsq.symm
  have hSU : covariantJetNormSq (I := I) (M := M) g 2
      (sharpFlatEndoCc (I := I) g gU) ≤ S ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gU) ≤
          Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 U) :=
        hsharpBdd gU U hU hUtie hδU_le hδU0 hδU
      _ ≤ S0 := by
        dsimp only [S0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hU2) hKs
      _ = S ^ 2 := hSsq.symm
  have hSD : covariantJetNormSq (I := I) (M := M) g 2
      (sharpFlatEndoCc (I := I) g gT -
        sharpFlatEndoCc (I := I) g gU) ≤
      (Cs * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
        (2 : ℝ) (T - U)‖) ^ 2 := by
    exact hsharpPair gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU hTHss hUHss
  exact ⟨hST, hSU, hSD⟩

end DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism

end
