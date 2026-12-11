module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphismJetBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotDifferenceFactor
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.CoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.H2
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private noncomputable def fullSlot2
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 2 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
    (metricComparisonEndomorphismField (I := I) (M := M) g gm)

private noncomputable def perturbSlot2
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1
    (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T)

omit [I.Boundaryless] in
private theorem insert1_iteratedCovGrad_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)‖ ≤
      3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ := by
  classical
  set F : M → ℝ := fun x => 3 *
    riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)).toSection x)
  have hFint : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 1 (1 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ))).const_mul _
  have hpt : ∀ x,
      riemannianFiberNormSq (I := I) (M := M) g 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)).toSection x) ≤
        F x := by
    intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
      (I := I) (M := M) g 1 Λ i x
    rw [hDim] at h
    norm_num at h
    simpa only [F, Nat.reduceAdd] using h
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)) F hFint hpt
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 1 (1 + i)]
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  refine le_of_sq_le_sq ?_
    (mul_nonneg (by norm_num) (norm_nonneg _))
  calc
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Λ)‖ ^ 2
        ≤ 3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ^ 2 := hsq
    _ ≤ (3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖) ^ 2 := by
      nlinarith [sq_nonneg
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖]

omit [I.Boundaryless] in
private theorem perturbSlot2_iteratedCovGrad_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 i
        (perturbSlot2 (I := I) (M := M) g T)‖ ≤
      3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ := by
  let Λ := DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T
  have hslot := insert1_iteratedCovGrad_le hDim g i Λ
  have hbase :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ)‖ ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ := by
    rw [show Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0 Λ =
        DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g T)) from by
      simpa only [Λ] using DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g T]
    calc
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g T))‖ := by
            simpa only [Nat.zero_add, Nat.reduceAdd] using
              norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
                (I := I) (M := M) g 0
                (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 2) 1)
                  (ccTensor02Symm (I := I) (M := M) g T)) i
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i
          (ccTensor02Symm (I := I) (M := M) g T)‖ :=
        perm_iteratedCovGrad_norm (I := I) (M := M) g
          (Equiv.swap (0 : Fin 2) 1)
          (ccTensor02Symm (I := I) (M := M) g T) i
      _ ≤ _ := symm_iteratedCovGrad_norm (I := I) (M := M) g T i
  exact hslot.trans
    (mul_le_mul_of_nonneg_left hbase (by norm_num))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem fullSlot2_decomp
    (g gm : SmoothRiemannianMetric I M) :
    fullSlot2 (I := I) (M := M) g gm =
      inverseMetricDifferenceSlotCoefficient (I := I) g gm +
        fullSlot2 (I := I) (M := M) g g := by
  rw [fullSlot2, metricComparisonEndomorphismField_diff_split (I := I) (M := M) g gm,
    slotInsertEndoCc_add_local,
    Integration.L2.Tensor.inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc (I := I) g gm]
  rfl

omit [BoundarylessManifold I M] in
private theorem jet3_fiber_c2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A : SmoothCcTensor g r s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g r s x
            (A.toSection x) ≤
          C ^ 2 * (∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g r s
  refine ⟨C, hC, ?_⟩
  intro A x
  have hrange :
      Finset.range (Module.finrank ℝ E / 2 + 2) =
        Finset.range 3 := by
    rw [hDim]
  simpa only [hrange] using hbound A x

private theorem perturbSlot2_jet
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 2,
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (perturbSlot2 (I := I) (M := M) g T)‖ ^ 2) ≤
        (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
  obtain ⟨Chs, hChs, hhs⟩ := hs2_low2 (I := I) (M := M) g 2
  refine ⟨3 * Chs, mul_nonneg (by norm_num) hChs, ?_⟩
  intro T
  calc
    (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (perturbSlot2 (I := I) (M := M) g T)‖ ^ 2) ≤
        ∑ j ∈ Finset.range 3,
          (3 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact pow_le_pow_left₀ (norm_nonneg _)
        (perturbSlot2_iteratedCovGrad_le (I := I) (M := M) hDim g T j) 2
    _ = 9 * (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 9 * (Chs *
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (hhs T) (by norm_num)
    _ = (3 * Chs *
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖) ^ 2 := by
      ring


theorem invCoeff_h2_lip
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (y : M) (v w : TangentSpace I y),
          gT.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g T y v w) →
        (∀ (y : M) (v w : TangentSpace I y),
          gU.inner y v w =
            g.inner y v w +
              ccTensorBilinSymm (I := I) g U y v w) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
              ((inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                inverseMetricDifferenceSlotCoefficient (I := I) g gU).toSection x) ≤
            (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - U)‖) ^ 2) ∧
          (∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) ≤
            (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (T - U)‖) ^ 2 := by
  classical
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    exists_inverseMetricDifferenceSlotCoefficient_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨Cp, hCp, hpert⟩ :=
    perturbSlot2_jet (I := I) (M := M) hDim g
  obtain ⟨Cmul, hCmul, hmul⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 2 2 2
  obtain ⟨Cpt, hCpt, hpoint⟩ :=
    jet3_fiber_c2 (I := I) (M := M) hDim g 2 2
  let J0 : ℝ := ∑ j ∈ Finset.range 3,
    ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
      (fullSlot2 (I := I) (M := M) g g)‖ ^ 2
  let B0 : ℝ := Real.sqrt J0
  let Z : ℝ := 2 * ((Cinv * ρ) ^ 2 + B0 ^ 2)
  let A : ℝ := Real.sqrt Z
  let C0 : ℝ := Cmul ^ 2 * Cp * A ^ 2
  let C : ℝ := (Cpt + 1) * C0
  have hJ0 : 0 ≤ J0 := by
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
      (fullSlot2 (I := I) (M := M) g g)
  have hB0 : 0 ≤ B0 := Real.sqrt_nonneg _
  have hB0sq : B0 ^ 2 = J0 := by
    simpa only [B0] using Real.sq_sqrt hJ0
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = Z := by
    simpa only [A] using Real.sq_sqrt hZ
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg
      (add_nonneg hCpt (by norm_num)) hC0
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hT hU
  let NT : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let NU : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hNT : 0 ≤ NT := norm_nonneg _
  have hNU : 0 ≤ NU := norm_nonneg _
  have hN : 0 ≤ N := norm_nonneg _
  have hinvT :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g gT)‖ ^ 2) ≤
        (Cinv * NT) ^ 2 := by
    simpa only [NT] using (hinv T gT hT hTtie).2
  have hinvU :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) ≤
        (Cinv * NU) ^ 2 := by
    simpa only [NU] using (hinv U gU hU hUtie).2
  have hfullT :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (fullSlot2 (I := I) (M := M) g gT)‖ ^ 2) ≤ A ^ 2 := by
    rw [fullSlot2_decomp (I := I) (M := M) g gT]
    calc
      _ ≤ 2 * ((∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g gT)‖ ^ 2) +
          ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (fullSlot2 (I := I) (M := M) g g)‖ ^ 2) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * ((Cinv * NT) ^ 2 + J0) :=
        mul_le_mul_of_nonneg_left (add_le_add hinvT le_rfl)
          (by norm_num)
      _ ≤ 2 * ((Cinv * ρ) ^ 2 + B0 ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [hB0sq]
        exact add_le_add
          (pow_le_pow_left₀ (mul_nonneg hCinv hNT)
            (mul_le_mul_of_nonneg_left hT hCinv) 2) le_rfl
      _ = A ^ 2 := by rw [hAsq]
  have hfullU :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (fullSlot2 (I := I) (M := M) g gU)‖ ^ 2) ≤ A ^ 2 := by
    rw [fullSlot2_decomp (I := I) (M := M) g gU]
    calc
      _ ≤ 2 * ((∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) +
          ∑ j ∈ Finset.range 3,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (fullSlot2 (I := I) (M := M) g g)‖ ^ 2) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * ((Cinv * NU) ^ 2 + J0) :=
        mul_le_mul_of_nonneg_left (add_le_add hinvU le_rfl)
          (by norm_num)
      _ ≤ 2 * ((Cinv * ρ) ^ 2 + B0 ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [hB0sq]
        exact add_le_add
          (pow_le_pow_left₀ (mul_nonneg hCinv hNU)
            (mul_le_mul_of_nonneg_left hU hCinv) 2) le_rfl
      _ = A ^ 2 := by rw [hAsq]
  have hpert :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
          (perturbSlot2 (I := I) (M := M) g (T - U))‖ ^ 2) ≤
        (Cp * N) ^ 2 := by
    simpa only [N] using hpert (T - U)
  let Mid : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
      (perturbSlot2 (I := I) (M := M) g (T - U))
      (fullSlot2 (I := I) (M := M) g gT)
  have hMid :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j Mid‖ ^ 2) ≤
        (Cmul * (Cp * N) * A) ^ 2 := by
    exact hmul
      (perturbSlot2 (I := I) (M := M) g (T - U))
      (fullSlot2 (I := I) (M := M) g gT)
      (Cp * N) A (mul_nonneg hCp hN) hA hpert hfullT
  let Out : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
      (fullSlot2 (I := I) (M := M) g gU) Mid
  have hOut :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j Out‖ ^ 2) ≤
        (C0 * N) ^ 2 := by
    have hout0 := hmul
      (fullSlot2 (I := I) (M := M) g gU) Mid
      A (Cmul * (Cp * N) * A) hA
      (mul_nonneg (mul_nonneg hCmul (mul_nonneg hCp hN)) hA)
      hfullU hMid
    simpa only [C0, Out] using (show
      (Cmul * A * (Cmul * (Cp * N) * A)) ^ 2 =
        (C0 * N) ^ 2 by
          dsimp only [C0]
          ring ▸ hout0)
  let D : SmoothCcTensor g 2 2 :=
    inverseMetricDifferenceSlotCoefficient (I := I) g gT -
      inverseMetricDifferenceSlotCoefficient (I := I) g gU
  have hD :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j D‖ ^ 2) ≤
        (C0 * N) ^ 2 := by
    dsimp only [D]
    rw [inverseMetricDifferenceSlotCoefficient_sub_eq_neg_comp (I := I) (M := M)
      g gT gU T U hTtie hUtie]
    simpa only [Out, Mid, fullSlot2, perturbSlot2,
      iteratedCovGrad_neg, norm_neg] using hOut
  have hC0C : C0 ≤ C := by
    dsimp only [C]
    calc
      C0 = 1 * C0 := by ring
      _ ≤ (Cpt + 1) * C0 :=
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCpt) hC0
  have hCptC : Cpt * C0 ≤ C := by
    dsimp only [C]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC0
  have hjet :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j D‖ ^ 2) ≤
        (C * N) ^ 2 := by
    exact hD.trans
      (pow_le_pow_left₀ (mul_nonneg hC0 hN)
        (mul_le_mul_of_nonneg_right hC0C hN) 2)
  refine ⟨?_, ?_⟩
  · intro x
    have hpt := hpoint D x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (D.toSection x) ≤
        Cpt ^ 2 * (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j D‖ ^ 2) := hpt
      _ ≤ Cpt ^ 2 * (C0 * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg Cpt)
      _ = (Cpt * C0 * N) ^ 2 := by ring
      _ ≤ (C * N) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCpt hC0) hN)
          (mul_le_mul_of_nonneg_right hCptC hN) 2
  · simpa only [D, N] using hjet

end InnerProductSpaceModel

end Spectral
end Analysis
end DifferentialGeometry
