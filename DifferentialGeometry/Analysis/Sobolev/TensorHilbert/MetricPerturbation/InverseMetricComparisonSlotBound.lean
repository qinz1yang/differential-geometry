module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ComparisonEndomorphismCovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.SlotInsertionJetBound
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm

public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Geometry.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem exists_slotInsertEndoCc_metricComparisonEndomorphismField_covariantJetNormSq_difference_bound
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
        (R D2 : ℝ),
        0 ≤ R → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gU)) ≤
        (B R * D2) ^ 2 := by
  obtain ⟨Bh, hBh, hbdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_metricComparisonEndomorphism_slot_one_covariantJetNormSq_two_bound
      (E := E) (H := H) (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 2 2
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ → ℝ := fun R => C ^ 2 * fr * (Bh R) ^ 4
  let B : ℝ → ℝ := fun R => Real.sqrt (Z R)
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hZ : ∀ R : ℝ, 0 ≤ Z R := by
    intro R
    dsimp only [Z]
    positivity
  refine ⟨B, fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R D2 hR hD2 hT2 hU2 hTU2
  let LT : SmoothCcTensor g 2 2 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gT)
  let LU : SmoothCcTensor g 2 2 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (metricComparisonEndomorphismField (I := I) (M := M) g gU)
  let P : SmoothCcTensor g 2 2 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
      (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))
  let X : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 P LT
  let Y : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2 LU X
  have hsymm : ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    have hTs := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self
      (I := I) (M := M) g T hT
    have hUs := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self
      (I := I) (M := M) g U hU
    change ccTensor02Symm (I := I) (M := M) g T = T at hTs
    change ccTensor02Symm (I := I) (M := M) g U = U at hUs
    change ccTensor02Symm (I := I) (M := M) g (T - U) = T - U
    rw [ccTensor02Symm_sub, hTs, hUs]
  have hLT2 :
      covariantJetNormSq (I := I) (M := M) g 2 LT ≤ (Bh R) ^ 2 := by
    simpa only [LT] using
      hbdd gT T hT hTtie hδT_le hδT0 hδT R hR hT2
  have hLU2 :
      covariantJetNormSq (I := I) (M := M) g 2 LU ≤ (Bh R) ^ 2 := by
    simpa only [LU] using
      hbdd gU U hU hUtie hδU_le hδU0 hδU R hR hU2
  have hP2 :
      covariantJetNormSq (I := I) (M := M) g 2 P ≤ fr * D2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 P ≤
          fr * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
        simpa only [P, fr] using
          covariantJetNormSq_slotInsert_symmRaiseEndo_le (I := I) (M := M) g 2 (T - U) hsymm
      _ ≤ fr * D2 ^ 2 :=
        mul_le_mul_of_nonneg_left hTU2 hfr
  have hX2 :
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
        C * (fr * D2 ^ 2) * (Bh R) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 X ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 P *
            covariantJetNormSq (I := I) (M := M) g 2 LT := by
        simpa only [X] using happ P LT
      _ ≤ C * (fr * D2 ^ 2) *
            covariantJetNormSq (I := I) (M := M) g 2 LT := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP2 hC)
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g LT)
      _ ≤ C * (fr * D2 ^ 2) * (Bh R) ^ 2 := by
        exact mul_le_mul_of_nonneg_left hLT2
          (mul_nonneg hC (mul_nonneg hfr (sq_nonneg D2)))
  have hY2 :
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
        Z R * D2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 Y ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 LU *
            covariantJetNormSq (I := I) (M := M) g 2 X := by
        simpa only [Y] using happ LU X
      _ ≤ C * (Bh R) ^ 2 *
            covariantJetNormSq (I := I) (M := M) g 2 X := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLU2 hC)
          (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g X)
      _ ≤ C * (Bh R) ^ 2 *
            (C * (fr * D2 ^ 2) * (Bh R) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hX2
          (mul_nonneg hC (sq_nonneg (Bh R)))
      _ = Z R * D2 ^ 2 := by
        simp only [Z]
        ring
  have hcmp :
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
  have hslot :
      LT - LU =
        inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU := by
    simp only [LT, LU]
    rw [Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gT,
      Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gU,
      ← slotInsertEndoCc_sub, ← slotInsertEndoCc_sub,
      hcmp]
  rw [show
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gT) -
          Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gU) =
        LT - LU from rfl,
    hslot,
    inverseMetricDifferenceSlotCoefficient_sub_eq_neg_comp (I := I) (M := M) g gT gU T U hTtie hUtie,
    Analysis.Sobolev.covariantJetNormSq_neg (I := I) (M := M) g 2]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gU))
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
              (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U)))
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT)))) =
      covariantJetNormSq (I := I) (M := M) g 2 Y := rfl
    _ ≤ Z R * D2 ^ 2 := hY2
    _ = (B R * D2) ^ 2 := by
      rw [mul_pow, show (B R) ^ 2 = Z R by
        simpa only [B] using Real.sq_sqrt (hZ R)]

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end
