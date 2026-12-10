module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricDifferenceSlotCoefficient
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.MoserTameBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotDifferenceFactor

@[expose] public section

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing

open DifferentialGeometry.Geometry.Connection.OperatorField (ccOperatorFieldComp operatorFieldComposition_sub_left ccOperatorFieldComp_sub_right)
open DifferentialGeometry.Analysis.Spectral (covGrad_sub metricComparisonEndomorphismField metricComparisonEndomorphismField_apply inverseMetricDifferenceSlotCoefficient permCoeff Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self)

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem exists_covariantJetNormSq_three_operatorFieldComposition_fixed_left_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ)
    (Φ : SmoothCcTensor g r c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ W : SmoothCcTensor g p r,
        covariantJetNormSq (I := I) (M := M) g 3
            (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * covariantJetNormSq (I := I) (M := M) g 3 W := by
  obtain ⟨C₀, hC₀, happ⟩ :=
    exists_covariantJetNormSq_three_operatorFieldComposition_tame_bound (I := I) (M := M) hDim g p r c
  let C : ℝ := C₀ *
    (covariantJetNormSq (I := I) (M := M) g 3 Φ +
      covariantJetNormSq (I := I) (M := M) g 2 Φ)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg hC₀
      (add_nonneg
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g Φ)
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g Φ))
  refine ⟨C, hC, ?_⟩
  intro W
  have hW23 :
      covariantJetNormSq (I := I) (M := M) g 2 W ≤
        covariantJetNormSq (I := I) (M := M) g 3 W :=
    Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) W
  calc
    covariantJetNormSq (I := I) (M := M) g 3
        (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      C₀ * (covariantJetNormSq (I := I) (M := M) g 3 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W +
        covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 3 W) :=
      happ Φ W
    _ ≤ C₀ * (covariantJetNormSq (I := I) (M := M) g 3 Φ *
          covariantJetNormSq (I := I) (M := M) g 3 W +
        covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 3 W) := by
      apply mul_le_mul_of_nonneg_left _ hC₀
      exact add_le_add
        (mul_le_mul_of_nonneg_left hW23
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g Φ))
        le_rfl
    _ = C * covariantJetNormSq (I := I) (M := M) g 3 W := by
      simp only [C]
      ring

private theorem exists_covariantJetNormSq_three_operatorFieldComposition_fixed_right_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ)
    (W : SmoothCcTensor g p r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ Φ : SmoothCcTensor g r c,
        covariantJetNormSq (I := I) (M := M) g 3
            (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * covariantJetNormSq (I := I) (M := M) g 3 Φ := by
  obtain ⟨C₀, hC₀, happ⟩ :=
    exists_covariantJetNormSq_three_operatorFieldComposition_tame_bound (I := I) (M := M) hDim g p r c
  let C : ℝ := C₀ *
    (covariantJetNormSq (I := I) (M := M) g 2 W +
      covariantJetNormSq (I := I) (M := M) g 3 W)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg hC₀
      (add_nonneg
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W)
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g W))
  refine ⟨C, hC, ?_⟩
  intro Φ
  have hΦ23 :
      covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
        covariantJetNormSq (I := I) (M := M) g 3 Φ :=
    Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) Φ
  calc
    covariantJetNormSq (I := I) (M := M) g 3
        (ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      C₀ * (covariantJetNormSq (I := I) (M := M) g 3 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W +
        covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 3 W) :=
      happ Φ W
    _ ≤ C₀ * (covariantJetNormSq (I := I) (M := M) g 3 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W +
        covariantJetNormSq (I := I) (M := M) g 3 Φ *
          covariantJetNormSq (I := I) (M := M) g 3 W) := by
      apply mul_le_mul_of_nonneg_left _ hC₀
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hΦ23
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g W))
    _ = C * covariantJetNormSq (I := I) (M := M) g 3 Φ := by
      simp only [C]
      ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem metricComparisonEndomorphismField_sub_eq_differenceEndomorphismField_sub
    (g gT gU : SmoothRiemannianMetric I M) :
    metricComparisonEndomorphismField (I := I) (M := M) g gT -
        metricComparisonEndomorphismField (I := I) (M := M) g gU =
      metricComparisonDifferenceEndomorphismField (I := I) g gT -
        metricComparisonDifferenceEndomorphismField (I := I) g gU := by
  apply ContMDiffSection.ext
  intro x
  rw [ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro v
  rw [sub_apply, sub_apply,
    metricComparisonEndomorphismField_apply, metricComparisonEndomorphismField_apply,
    show metricComparisonDifferenceEndomorphismField (I := I) g gT x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gT x from rfl,
    show metricComparisonDifferenceEndomorphismField (I := I) g gU x =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.metricComparisonDifferenceEndomorphism (I := I) g gU x from rfl,
    metricComparisonEndomorphism_eq_diff_add_id (I := I) g gT x v,
    metricComparisonEndomorphism_eq_diff_add_id (I := I) g gU x v]
  abel

private def koszulPermutationCoefficient
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  (1 / 2 : ℝ) •
    (permCoeff (I := I) (M := M) g (Equiv.swap (0 : Fin 3) 2) +
      permCoeff (I := I) (M := M) g (finRotate 3) -
      permCoeff (I := I) (M := M) g (Equiv.swap (1 : Fin 3) 2))

private theorem exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 3
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨BF, hBF, hfull⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨CK, hCK, hright⟩ :=
    exists_covariantJetNormSq_three_operatorFieldComposition_fixed_right_bound (I := I) (M := M) hDim g 3 3 3
      (koszulPermutationCoefficient (I := I) (M := M) g)
  obtain ⟨CP, hCP, hleft⟩ :=
    exists_covariantJetNormSq_three_operatorFieldComposition_fixed_left_bound (I := I) (M := M) hDim g 3 3 3
      (permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation)
  let Z : ℝ := CP * CK
  let C : ℝ := Real.sqrt Z
  let B : ℝ → ℝ := fun R => C * (3 * BF R)
  have hZ : 0 ≤ Z := mul_nonneg hCP hCK
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = Z := by
    simpa only [C] using Real.sq_sqrt hZ
  refine ⟨B, fun R hR => mul_nonneg hC
    (mul_nonneg (by norm_num) (hBF R hR)), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  let Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
    metricComparisonEndomorphismField (I := I) (M := M) g gT -
      metricComparisonEndomorphismField (I := I) (M := M) g gU
  let D : SmoothCcTensor g 3 3 :=
    Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2 Λ
  let K : SmoothCcTensor g 3 3 :=
    koszulPermutationCoefficient (I := I) (M := M) g
  let P : SmoothCcTensor g 3 3 :=
    permCoeff (I := I) (M := M) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
  let Mid : SmoothCcTensor g 3 3 :=
    ccOperatorFieldComp (I := I) (M := M) g 3 3 3 D K
  let Q : ℝ := D3 + D2 + A * D2
  have hQ : 0 ≤ Q :=
    add_nonneg (add_nonneg hD3 hD2) (mul_nonneg hA hD2)
  have hslot1 :
      covariantJetNormSq (I := I) (M := M) g 3
          (Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ) ≤
        (BF R * Q) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 3
        (Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g gT -
            metricComparisonEndomorphismField (I := I) (M := M) g gU)) ≤ _
    rw [metricComparisonEndomorphismField_sub_eq_differenceEndomorphismField_sub
      (I := I) (M := M) g gT gU, slotInsertEndoCc_sub]
    have hTslot :
        Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonDifferenceEndomorphismField (I := I) g gT) =
          inverseMetricDifferenceSlotCoefficient (I := I) g gT :=
      (Analysis.Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT).symm
    have hUslot :
        Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonDifferenceEndomorphismField (I := I) g gU) =
          inverseMetricDifferenceSlotCoefficient (I := I) g gU :=
      (Analysis.Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU).symm
    rw [hTslot, hUslot]
    exact hfull gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have hslot2 :
      covariantJetNormSq (I := I) (M := M) g 3 D ≤
        (3 * BF R * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 3 D ≤
          (Module.finrank ℝ E : ℝ) *
            covariantJetNormSq (I := I) (M := M) g 3
              (Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ) := by
        simpa only [D, Nat.reduceAdd] using
          covariantJetNormSq_slotInsertEndoCc_succ_le (I := I) (M := M) g 1 3 Λ
      _ = 3 * covariantJetNormSq (I := I) (M := M) g 3
            (Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ) := by
        rw [hDim]
        norm_num
      _ ≤ 3 * (BF R * Q) ^ 2 :=
        mul_le_mul_of_nonneg_left hslot1 (by norm_num)
      _ ≤ (3 * BF R * Q) ^ 2 := by
        nlinarith only [sq_nonneg (BF R * Q)]
  have hMid :
      covariantJetNormSq (I := I) (M := M) g 3 Mid ≤
        CK * (3 * BF R * Q) ^ 2 :=
    (hright D).trans
      (mul_le_mul_of_nonneg_left hslot2 hCK)
  have heq :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid := by
    change
      ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P
            (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
                (metricComparisonEndomorphismField (I := I) (M := M) g gT)) K) -
          ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P
            (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
                (metricComparisonEndomorphismField (I := I) (M := M) g gU)) K) =
        ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right, ← operatorFieldComposition_sub_left]
    simp only [Mid, D, Λ, slotInsertEndoCc_sub]
  rw [heq]
  calc
    covariantJetNormSq (I := I) (M := M) g 3
        (ccOperatorFieldComp (I := I) (M := M) g 3 3 3 P Mid) ≤
      CP * covariantJetNormSq (I := I) (M := M) g 3 Mid :=
        hleft Mid
    _ ≤ CP * (CK * (3 * BF R * Q) ^ 2) :=
      mul_le_mul_of_nonneg_left hMid hCP
    _ = (B R * Q) ^ 2 := by
      change C ^ 2 = CP * CK at hCsq
      dsimp only [B]
      rw [show CP * (CK * (3 * BF R * Q) ^ 2) =
          (CP * CK) * (3 * BF R * Q) ^ 2 by ring, ← hCsq]
      ring

theorem exists_ricciConnectionDerivativeCoefficient_covariantJetNormSq_tame_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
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
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 D3 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU) ≤
        (B R * (D3 + D2 + A * D2)) ^ 2 := by
  obtain ⟨BC, hBC, hconn⟩ :=
    exists_connectionDifferenceLowOrderOperator_covariantJetNormSq_tame_difference_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 4
  let P : SmoothCcTensor g 4 4 :=
    permCoeff (I := I) (M := M) g Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
  let L : ℝ := Ca * covariantJetNormSq (I := I) (M := M) g 2 P
  let C : ℝ := Real.sqrt L
  let B : ℝ → ℝ := fun R => C * BC R
  have hL : 0 ≤ L :=
    mul_nonneg hCa (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = L := by
    simpa only [C] using Real.sq_sqrt hL
  refine ⟨B, fun R hR => mul_nonneg hC (hBC R hR), ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  let D : SmoothCcTensor g 3 3 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT -
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU
  let G : SmoothCcTensor g 3 4 :=
    covGrad (I := I) (M := M) g 3 3 D
  let Q : ℝ := D3 + D2 + A * D2
  have hconn' :
      covariantJetNormSq (I := I) (M := M) g 3 D ≤
        (BC R * Q) ^ 2 := by
    simpa only [D, Q] using
      hconn gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU
        R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hU3 hTU2 hTU3
  have hG :
      covariantJetNormSq (I := I) (M := M) g 2 G ≤
        (BC R * Q) ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_two_covGrad_le_three (I := I) (M := M) g D).trans hconn'
  have heq :
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gT -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeCoefficient (I := I) (M := M) g gU =
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P G := by
    change
      ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P
          (covGrad (I := I) (M := M) g 3 3
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gT)) -
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P
          (covGrad (I := I) (M := M) g 3 3
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gU)) =
        ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P G
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right, ← covGrad_sub]
  rw [heq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 3 4 4 P G) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2 P *
        covariantJetNormSq (I := I) (M := M) g 2 G :=
      happ P G
    _ ≤ L * (BC R * Q) ^ 2 := by
      simpa only [L] using
        mul_le_mul_of_nonneg_left hG
          (mul_nonneg hCa
            (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P))
    _ = (B R * Q) ^ 2 := by
      simp only [B]
      rw [mul_pow, ← hCsq]
      ring

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing

end
