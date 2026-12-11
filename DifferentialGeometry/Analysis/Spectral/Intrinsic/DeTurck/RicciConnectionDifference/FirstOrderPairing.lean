module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.BackgroundDifferenceFirstDerivativePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.FirstOrderKernel
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.SecondOrderCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PureTraceDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.FirstOrderCoefficient

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.RicciFlow

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

private noncomputable def fourOf
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 4 2) :
    SmoothCcTensor g 4 2 :=
  ((1 : ℝ) / 2) •
    (Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 P
        fourTraceArgPerm0231 +
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 P
        fourTraceArgPerm0321 -
      P -
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 P
        fourTraceArgumentDoubleTransposition)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem four_eq
    (g gm : SmoothRiemannianMetric I M) :
    ricciCometricFourTraceCoefficient (I := I) g gm =
      fourOf (I := I) (M := M) g
        (pureTrace (I := I) (M := M) g gm 2) := by
  rw [← pure_eq (I := I) (M := M) g gm]
  exact ricciCometricFourTraceCoefficient_eq_reindex_combination
    (I := I) g gm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem four_sub
    (g : SmoothRiemannianMetric I M) (P Q : SmoothCcTensor g 4 2) :
    fourOf (I := I) (M := M) g (P - Q) =
      fourOf (I := I) (M := M) g P -
        fourOf (I := I) (M := M) g Q := by
  simp only [fourOf, reindex_sub_c1 (I := I) (M := M) g 4 2,
    smul_sub]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem four_h2
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 4 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (fourOf (I := I) (M := M) g P) ≤
      22 * covariantJetNormSq (I := I) (M := M) g 2 P := by
  let R₁ : SmoothCcTensor g 4 2 :=
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 P
      fourTraceArgPerm0231
  let R₂ : SmoothCcTensor g 4 2 :=
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 P
      fourTraceArgPerm0321
  let R₃ : SmoothCcTensor g 4 2 :=
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2 P
      fourTraceArgumentDoubleTransposition
  have hR₁ :
      covariantJetNormSq (I := I) (M := M) g 2 R₁ =
        covariantJetNormSq (I := I) (M := M) g 2 P :=
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g P fourTraceArgPerm0231
  have hR₂ :
      covariantJetNormSq (I := I) (M := M) g 2 R₂ =
        covariantJetNormSq (I := I) (M := M) g 2 P :=
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g P fourTraceArgPerm0321
  have hR₃ :
      covariantJetNormSq (I := I) (M := M) g 2 R₃ =
        covariantJetNormSq (I := I) (M := M) g 2 P :=
    covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M) g P fourTraceArgumentDoubleTransposition
  have h12 :
      covariantJetNormSq (I := I) (M := M) g 2 (R₁ + R₂) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    have h := covariantJetNormSq_add_le (I := I) (M := M) g 2 R₁ R₂
    rw [hR₁, hR₂] at h
    linarith
  have h123 :
      covariantJetNormSq (I := I) (M := M) g 2 (R₁ + R₂ - P) ≤
        10 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    have h := DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 (R₁ + R₂) P
    nlinarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P]
  have h1234 :
      covariantJetNormSq (I := I) (M := M) g 2 (R₁ + R₂ - P - R₃) ≤
        22 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    have h := DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 (R₁ + R₂ - P) R₃
    rw [hR₃] at h
    nlinarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P]
  change covariantJetNormSq (I := I) (M := M) g 2
      (((1 : ℝ) / 2) • (R₁ + R₂ - P - R₃)) ≤ _
  rw [covariantJetNormSq_smul]
  calc
    ((1 : ℝ) / 2) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2 (R₁ + R₂ - P - R₃) ≤
      covariantJetNormSq (I := I) (M := M) g 2 (R₁ + R₂ - P - R₃) := by
        nlinarith [covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g
          (R₁ + R₂ - P - R₃)]
    _ ≤ 22 * covariantJetNormSq (I := I) (M := M) g 2 P := h1234

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem linearizedRicciConnectionDifferenceOrderOneCoefficient_sub
    (g gT gU : SmoothRiemannianMetric I M) :
    RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g gT -
        RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g gU =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2
          (ricciCometricFourTraceCoefficient (I := I) g gU)
          (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gT -
            linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gU) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2
          (ricciCometricFourTraceCoefficient (I := I) g gT -
            ricciCometricFourTraceCoefficient (I := I) g gU)
          (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gT) := by
  rw [linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
      (I := I) (M := M) g gT,
    linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
      (I := I) (M := M) g gU,
    OperatorField.ccOperatorFieldComp_sub_right, OperatorField.operatorFieldComposition_sub_left]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connIns_zero
    (g : SmoothRiemannianMetric I M) :
    connectionDifferenceContravariantInsertionField (I := I) g g = 0 := by
  have h := connIns_sub_eq (I := I) (M := M) g g g
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
    (I := I) (M := M) g g,
    ConnectionDifference.connectionDifferenceSection_self (I := I) (M := M) g]
  rw [show RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation = connectionDifferenceContractionInputCycleZeroTwoOne from rfl]
  simpa only [sub_self] using h.symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ricciKer_zero
    (g : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g g = 0 := by
  have hzero :
      kerOfIns (I := I) (M := M) g
          (0 : SmoothCcTensor g 3 4) = 0 := by
    have h := kerOfIns_sub (I := I) (M := M) g
      (0 : SmoothCcTensor g 3 4) 0
    simpa only [sub_self] using h
  rw [ricciKer_eq (I := I) (M := M) g g,
    connIns_zero (I := I) (M := M) g, hzero]

private theorem twenty_two_sq_le_five_sq (x : ℝ) :
    22 * x ^ 2 ≤ (5 * x) ^ 2 := by
  nlinarith [sq_nonneg x]

theorem exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let D2 :=
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
              (I := I) (M := M) g gT -
            RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
              (I := I) (M := M) g gU) ≤
        (B0 * D3 + B1 * D2 + B1 * A * D2) ^ 2 := by
  obtain ⟨ρp, Cp, hρp, hCp, hpurePair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, Cb, hρb, hCb, hpureBdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  obtain ⟨K0, K1, hK0, hK1, hker⟩ :=
    ricciKer_sub_tame (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 3 4 2
  let ρ : ℝ := min ρp ρb
  let R0 : ℝ := Ch * ρ
  let X0 : ℝ := K0 R0
  let X1 : ℝ := K1 R0 * Ch
  let Y0 : ℝ := K0 0 + K1 0 + K1 0 * R0
  let H0 : ℝ := Real.sqrt Ca
  let H : ℝ := 2 * H0
  let B0 : ℝ := H * (5 * Cb * X0)
  let B1 : ℝ := H * (5 * Cb * X1 + 5 * Cp * Y0)
  have hρ : 0 < ρ := lt_min hρp hρb
  have hR0 : 0 ≤ R0 := mul_nonneg hCh hρ.le
  have hX0 : 0 ≤ X0 := hK0 R0 hR0
  have hX1 : 0 ≤ X1 := mul_nonneg (hK1 R0 hR0) hCh
  have hY0 : 0 ≤ Y0 := by
    exact add_nonneg
      (add_nonneg (hK0 0 (by norm_num)) (hK1 0 (by norm_num)))
      (mul_nonneg (hK1 0 (by norm_num)) hR0)
  have hH0 : 0 ≤ H0 := Real.sqrt_nonneg _
  have hH0sq : H0 ^ 2 = Ca := by
    simpa only [H0] using Real.sq_sqrt hCa
  have hH : 0 ≤ H := mul_nonneg (by norm_num) hH0
  have hB0 : 0 ≤ B0 :=
    mul_nonneg hH (mul_nonneg (mul_nonneg (by norm_num) hCb) hX0)
  have hB1 : 0 ≤ B1 :=
    mul_nonneg hH
      (add_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hCb) hX1)
        (mul_nonneg (mul_nonneg (by norm_num) hCp) hY0))
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0
    hδT hδU hδZ hTHs hUHs A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let TrT : SmoothCcTensor g 4 2 :=
    ricciCometricFourTraceCoefficient (I := I) g gT
  let TrU : SmoothCcTensor g 4 2 :=
    ricciCometricFourTraceCoefficient (I := I) g gU
  let KT : SmoothCcTensor g 3 4 :=
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gT
  let KU : SmoothCcTensor g 3 4 :=
    linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g gU
  let XD : ℝ := X0 * D3 + X1 * N + X1 * A * N
  let YT : ℝ := Y0 * A
  have hN : 0 ≤ N := norm_nonneg _
  have hTHsp : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρp := hTHs.trans (min_le_left _ _)
  have hUHsp : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρp := hUHs.trans (min_le_left _ _)
  have hTHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρb := hTHs.trans (min_le_right _ _)
  have hUHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρb := hUHs.trans (min_le_right _ _)
  have hpD := hpurePair T U gT gU hTtie hUtie hTHsp hUHsp
  have hpU := hpureBdd U gU hUtie hUHsb
  have hTrD :
      covariantJetNormSq (I := I) (M := M) g 2 (TrT - TrU) ≤
        (5 * Cp * N) ^ 2 := by
    have heq : TrT - TrU =
        fourOf (I := I) (M := M) g
          (pureTrace (I := I) (M := M) g gT 2 -
            pureTrace (I := I) (M := M) g gU 2) := by
      rw [show TrT =
          fourOf (I := I) (M := M) g
            (pureTrace (I := I) (M := M) g gT 2) by
            exact four_eq (I := I) (M := M) g gT,
        show TrU =
          fourOf (I := I) (M := M) g
            (pureTrace (I := I) (M := M) g gU 2) by
            exact four_eq (I := I) (M := M) g gU,
        ← four_sub]
    rw [heq]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (fourOf (I := I) (M := M) g
            (pureTrace (I := I) (M := M) g gT 2 -
              pureTrace (I := I) (M := M) g gU 2)) ≤
        22 * covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gT 2 -
            pureTrace (I := I) (M := M) g gU 2) :=
        four_h2 (I := I) (M := M) g _
      _ ≤ 22 * (Cp * N) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [N] using hpD
      _ ≤ (5 * Cp * N) ^ 2 := by
        simpa only [mul_assoc] using
          twenty_two_sq_le_five_sq (Cp * N)
  have hTrU :
      covariantJetNormSq (I := I) (M := M) g 2 TrU ≤
        (5 * Cb) ^ 2 := by
    rw [show TrU =
        fourOf (I := I) (M := M) g
          (pureTrace (I := I) (M := M) g gU 2) by
      exact four_eq (I := I) (M := M) g gU]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (fourOf (I := I) (M := M) g
            (pureTrace (I := I) (M := M) g gU 2)) ≤
        22 * covariantJetNormSq (I := I) (M := M) g 2
          (pureTrace (I := I) (M := M) g gU 2) :=
        four_h2 (I := I) (M := M) g _
      _ ≤ 22 * Cb ^ 2 :=
        mul_le_mul_of_nonneg_left hpU (by norm_num)
      _ ≤ (5 * Cb) ^ 2 := twenty_two_sq_le_five_sq Cb
  have hU2 :
      covariantJetNormSq (I := I) (M := M) g 2 U ≤ R0 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 U ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) U‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs U
      _ ≤ (Ch * ρ) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hUHs hCh) 2
      _ = R0 ^ 2 := rfl
  have hTU2 :
      covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
        (Ch * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
  have hKD :
      covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤ XD ^ 2 := by
    have hraw := hker gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R0 A (Ch * N) D3 hR0 hA (mul_nonneg hCh hN) hD3
      hU2 hT3 hTU2 hTU3
    convert hraw using 1
    simp only [XD, X0, X1]
    ring
  let JT2 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 T
  let DT : ℝ := Real.sqrt JT2
  have hJT2 : 0 ≤ JT2 := by
    exact covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T
  have hDT : 0 ≤ DT := Real.sqrt_nonneg _
  have hDTsq : DT ^ 2 = JT2 := by
    simpa only [DT] using Real.sq_sqrt hJT2
  have hJT23 : JT2 ≤ covariantJetNormSq (I := I) (M := M) g 3 T := by
    simpa only [JT2] using
      covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) T
  have hDTA : DT ≤ A := by
    apply le_of_sq_le_sq
    · rw [hDTsq]
      exact hJT23.trans hT3
    · exact hA
  have hT2R :
      JT2 ≤ R0 ^ 2 := by
    calc
      JT2 ≤ (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
          (2 : ℝ) T‖) ^ 2 := by
        simpa only [JT2, covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * ρ) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs hCh) 2
      _ = R0 ^ 2 := rfl
  have hDTR : DT ≤ R0 := by
    apply le_of_sq_le_sq
    · rw [hDTsq]
      exact hT2R
    · exact hR0
  have hZsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g
          (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
  have hZtie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v =
        g.inner x u v +
          ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  have hzero2 :
      covariantJetNormSq (I := I) (M := M) g 2
          (0 : SmoothCcTensor g 0 2) = 0 := by
    have h := covariantJetNormSq_smul (I := I) (M := M) g 2 0
      (0 : SmoothCcTensor g 0 2)
    simpa using h
  have hKTraw := hker gT g T (0 : SmoothCcTensor g 0 2)
    hT hZsymm hTtie hZtie
    hδ_le hδ0 hδT hδ_le hδ0 hδZ
    0 A DT A (by norm_num) hA hDT hA
    (by rw [hzero2]; norm_num)
    hT3
    (by simpa only [sub_zero, JT2] using le_of_eq hDTsq.symm)
    (by simpa only [sub_zero] using hT3)
  have hKTraw' :
      covariantJetNormSq (I := I) (M := M) g 2 KT ≤
        (K0 0 * A + K1 0 * DT + K1 0 * A * DT) ^ 2 := by
    simpa only [KT, ricciKer_zero (I := I) (M := M) g, sub_zero]
      using hKTraw
  have hmid : K1 0 * DT ≤ K1 0 * A :=
    mul_le_mul_of_nonneg_left hDTA (hK1 0 (by norm_num))
  have hlast : K1 0 * A * DT ≤ K1 0 * A * R0 :=
    mul_le_mul_of_nonneg_left hDTR
      (mul_nonneg (hK1 0 (by norm_num)) hA)
  have hamp :
      K0 0 * A + K1 0 * DT + K1 0 * A * DT ≤ YT := by
    calc
      K0 0 * A + K1 0 * DT + K1 0 * A * DT ≤
          K0 0 * A + K1 0 * A + K1 0 * A * R0 :=
        add_le_add (add_le_add le_rfl hmid) hlast
      _ = YT := by
        simp only [YT, Y0]
        ring
  have hamp0 :
      0 ≤ K0 0 * A + K1 0 * DT + K1 0 * A * DT :=
    add_nonneg
      (add_nonneg (mul_nonneg (hK0 0 (by norm_num)) hA)
        (mul_nonneg (hK1 0 (by norm_num)) hDT))
      (mul_nonneg (mul_nonneg (hK1 0 (by norm_num)) hA) hDT)
  have hKT :
      covariantJetNormSq (I := I) (M := M) g 2 KT ≤ YT ^ 2 :=
    hKTraw'.trans (pow_le_pow_left₀ hamp0 hamp 2)
  let Z1 : ℝ := H0 * (5 * Cb) * XD
  let Z2 : ℝ := H0 * (5 * Cp) * YT * N
  have hXD : 0 ≤ XD :=
    add_nonneg
      (add_nonneg (mul_nonneg hX0 hD3)
        (mul_nonneg hX1 hN))
      (mul_nonneg (mul_nonneg hX1 hA) hN)
  have hYT : 0 ≤ YT := mul_nonneg hY0 hA
  have hZ1 : 0 ≤ Z1 :=
    mul_nonneg
      (mul_nonneg hH0 (mul_nonneg (by norm_num) hCb)) hXD
  have hZ2 : 0 ≤ Z2 :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg hH0 (mul_nonneg (by norm_num) hCp)) hYT) hN
  let V1 : SmoothCcTensor g 3 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2 TrU (KT - KU)
  let V2 : SmoothCcTensor g 3 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 2 (TrT - TrU) KT
  have hV1 :
      covariantJetNormSq (I := I) (M := M) g 2 V1 ≤ Z1 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 V1 ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2 TrU *
            covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) := by
        simpa only [V1] using happ TrU (KT - KU)
      _ ≤ Ca * (5 * Cb) ^ 2 * XD ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hTrU hCa) hKD
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g (KT - KU))
          (mul_nonneg hCa (sq_nonneg (5 * Cb)))
      _ = Z1 ^ 2 := by
        simp only [Z1]
        rw [← hH0sq]
        ring
  have hV2 :
      covariantJetNormSq (I := I) (M := M) g 2 V2 ≤ Z2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 V2 ≤
          Ca * covariantJetNormSq (I := I) (M := M) g 2 (TrT - TrU) *
            covariantJetNormSq (I := I) (M := M) g 2 KT := by
        simpa only [V2] using happ (TrT - TrU) KT
      _ ≤ Ca * (5 * Cp * N) ^ 2 * YT ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hTrD hCa) hKT
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g KT)
          (mul_nonneg hCa (sq_nonneg (5 * Cp * N)))
      _ = Z2 ^ 2 := by
        simp only [Z2]
        rw [← hH0sq]
        ring
  have hlin :
      2 * (Z1 + Z2) ≤
        B0 * D3 + B1 * N + B1 * A * N := by
    have hextra : 0 ≤ H0 * (5 * Cp * Y0 * N) :=
      by positivity
    calc
      2 * (Z1 + Z2) ≤
          2 * (Z1 + Z2) + 2 * (H0 * (5 * Cp * Y0 * N)) :=
        le_add_of_nonneg_right (mul_nonneg (by norm_num) hextra)
      _ = B0 * D3 + B1 * N + B1 * A * N := by
        simp only [Z1, Z2, B0, B1, H, XD, YT, X0, X1, Y0]
        ring
  have hlin0 : 0 ≤ 2 * (Z1 + Z2) :=
    mul_nonneg (by norm_num) (add_nonneg hZ1 hZ2)
  rw [linearizedRicciConnectionDifferenceOrderOneCoefficient_sub (I := I) (M := M) g gT gU]
  change covariantJetNormSq (I := I) (M := M) g 2 (V1 + V2) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (V1 + V2) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 V1 +
          covariantJetNormSq (I := I) (M := M) g 2 V2) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 V1 V2
    _ ≤ 2 * (Z1 ^ 2 + Z2 ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hV1 hV2) (by norm_num)
    _ ≤ (2 * (Z1 + Z2)) ^ 2 := by
      simpa only [mul_one] using
        Analysis.two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hZ1 hZ2 zero_le_one
    _ ≤ (B0 * D3 + B1 * N + B1 * A * N) ^ 2 :=
      pow_le_pow_left₀ hlin0 hlin 2

theorem ricciDeTurckRemainderFirstOrderCoefficient_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let D2 :=
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          ((-2 : ℝ) •
              (RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gT -
                RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gU) +
            (RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g -
              RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g)) ≤
        (B0 * D3 + B1 * D2 + B1 * A * D2) ^ 2 := by
  obtain ⟨ρr, R0, R1, hρr, hR0, hR1, hricci⟩ :=
    exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρl, L0, L1, hρl, hL0, hL1, hlie⟩ :=
    deTurckLieFirstOrder_pairing_h2_bound (I := I) (M := M) hDim g
  let ρ : ℝ := min ρr ρl
  let B0 : ℝ := 4 * R0 + 2 * L0
  let B1 : ℝ := 4 * R1 + 2 * L1
  have hρ : 0 < ρ := lt_min hρr hρl
  have hB0 : 0 ≤ B0 :=
    add_nonneg (mul_nonneg (by norm_num) hR0)
      (mul_nonneg (by norm_num) hL0)
  have hB1 : 0 ≤ B1 :=
    add_nonneg (mul_nonneg (by norm_num) hR1)
      (mul_nonneg (by norm_num) hL1)
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ hTHs hUHs
    A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let XR : ℝ := R0 * D3 + R1 * N + R1 * A * N
  let XL : ℝ := L0 * D3 + L1 * N + L1 * A * N
  let VR : SmoothCcTensor g 3 2 :=
    RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gT -
      RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gU
  let VL : SmoothCcTensor g 3 2 :=
    RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g -
      RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g
  have hN : 0 ≤ N := norm_nonneg _
  have hXR : 0 ≤ XR :=
    add_nonneg
      (add_nonneg (mul_nonneg hR0 hD3) (mul_nonneg hR1 hN))
      (mul_nonneg (mul_nonneg hR1 hA) hN)
  have hXL : 0 ≤ XL :=
    add_nonneg
      (add_nonneg (mul_nonneg hL0 hD3) (mul_nonneg hL1 hN))
      (mul_nonneg (mul_nonneg hL1 hA) hN)
  have hVR :
      covariantJetNormSq (I := I) (M := M) g 2 VR ≤ XR ^ 2 := by
    simpa only [VR, XR, N] using
      hricci gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU hδZ
        (hTHs.trans (min_le_left _ _))
        (hUHs.trans (min_le_left _ _))
        A D3 hA hD3 hT3 hTU3
  have hVL :
      covariantJetNormSq (I := I) (M := M) g 2 VL ≤ XL ^ 2 := by
    simpa only [VL, XL, N] using
      hlie gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU
        (hTHs.trans (min_le_right _ _))
        (hUHs.trans (min_le_right _ _))
        A D3 hA hD3 hT3 hTU3
  have hRicS :
      covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR) ≤
        (2 * XR) ^ 2 := by
    rw [covariantJetNormSq_smul (I := I) (M := M) g 2]
    calc
      (-2 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 VR ≤
          (-2 : ℝ) ^ 2 * XR ^ 2 :=
        mul_le_mul_of_nonneg_left hVR (sq_nonneg _)
      _ = (2 * XR) ^ 2 := by ring
  change covariantJetNormSq (I := I) (M := M) g 2
      ((-2 : ℝ) • VR + VL) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        ((-2 : ℝ) • VR + VL) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR) +
        covariantJetNormSq (I := I) (M := M) g 2 VL) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-2 : ℝ) • VR) VL
    _ ≤ 2 * ((2 * XR) ^ 2 + XL ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hRicS hVL) (by norm_num)
    _ ≤ (2 * (2 * XR + XL)) ^ 2 := by
      calc
        2 * ((2 * XR) ^ 2 + XL ^ 2) ≤
            2 * (2 * XR + XL) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Analysis.sq_add_sq_le_sq_add_of_nonneg (mul_nonneg (by norm_num) hXR) hXL) (by norm_num)
        _ ≤ 4 * (2 * XR + XL) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = (2 * (2 * XR + XL)) ^ 2 := by ring
    _ = (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
      simp only [B0, B1, XR, XL]
      ring

theorem ricciDeTurckRemainderFirstOrderCoefficient_background_pairing_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ (1 : ℝ) / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let D2 := ‖CovariantJet.ccTensorToHs (I := I) (M := M)
        g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          ((-2 : ℝ) •
              (RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gT -
                RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
                  (I := I) (M := M) g gU) +
            (RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
              RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB)) ≤
        (B0 * D3 + B1 * D2 + B1 * A * D2) ^ 2 := by
  obtain ⟨ρr, R0, R1, hρr, hR0, hR1, hricci⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_linearizedRicciConnectionDifferenceOrderOneCoefficient_pairing_secondOrder_bound (I := I) (M := M) hDim g
  obtain ⟨ρl, L0, L1, hρl, hL0, hL1, hlie⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_deTurckLieFirstOrderCoefficient_backgroundDifference_pairing_secondOrder_bound (I := I) (M := M) hDim g gB
  let ρ : ℝ := min ρr ρl
  let B0 : ℝ := 4 * R0 + 2 * L0
  let B1 : ℝ := 4 * R1 + 2 * L1
  have hρ : 0 < ρ := lt_min hρr hρl
  have hB0 : 0 ≤ B0 :=
    add_nonneg (mul_nonneg (by norm_num) hR0)
      (mul_nonneg (by norm_num) hL0)
  have hB1 : 0 ≤ B1 :=
    add_nonneg (mul_nonneg (by norm_num) hR1)
      (mul_nonneg (by norm_num) hL1)
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hδZ hTHs hUHs
    A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let XR : ℝ := R0 * D3 + R1 * N + R1 * A * N
  let XL : ℝ := L0 * D3 + L1 * N + L1 * A * N
  let VR : SmoothCcTensor g 3 2 :=
    RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gT -
      RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField
        (I := I) (M := M) g gU
  let VL : SmoothCcTensor g 3 2 :=
    RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
      RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB
  have hN : 0 ≤ N := norm_nonneg _
  have hXR : 0 ≤ XR :=
    add_nonneg
      (add_nonneg (mul_nonneg hR0 hD3) (mul_nonneg hR1 hN))
      (mul_nonneg (mul_nonneg hR1 hA) hN)
  have hXL : 0 ≤ XL :=
    add_nonneg
      (add_nonneg (mul_nonneg hL0 hD3) (mul_nonneg hL1 hN))
      (mul_nonneg (mul_nonneg hL1 hA) hN)
  have hVR : covariantJetNormSq (I := I) (M := M) g 2 VR ≤ XR ^ 2 := by
    simpa only [VR, XR, N] using
      hricci gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU hδZ
        (hTHs.trans (min_le_left _ _))
        (hUHs.trans (min_le_left _ _))
        A D3 hA hD3 hT3 hTU3
  have hVL : covariantJetNormSq (I := I) (M := M) g 2 VL ≤ XL ^ 2 := by
    simpa only [VL, XL, N] using
      hlie gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδU
        (hTHs.trans (min_le_right _ _))
        (hUHs.trans (min_le_right _ _))
        A D3 hA hD3 hT3 hTU3
  have hRicS :
      covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR) ≤
        (2 * XR) ^ 2 := by
    rw [covariantJetNormSq_smul]
    nlinarith
  change covariantJetNormSq (I := I) (M := M) g 2
      ((-2 : ℝ) • VR + VL) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR + VL) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 ((-2 : ℝ) • VR) +
          covariantJetNormSq (I := I) (M := M) g 2 VL) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 ((-2 : ℝ) • VR) VL
    _ ≤ 2 * ((2 * XR) ^ 2 + XL ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hRicS hVL) (by norm_num)
    _ ≤ (2 * (2 * XR + XL)) ^ 2 := by
      nlinarith [sq_nonneg XR, sq_nonneg XL, mul_nonneg hXR hXL]
    _ = (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
      simp only [B0, B1, XR, XL]
      ring

end DifferentialGeometry.Analysis.Spectral

end
