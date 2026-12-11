module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.SecondOrderCoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ReverseMetricSlot
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.SecondOrderTraceCoefficient
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.TracePiecePairing
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.KernelRadiusFreeBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotDifferenceFactor
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie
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

private noncomputable def psiLeft
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 1 2 :=
  Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gm g))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem psi_eq
    (g gm : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gm g =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
        (psiLeft (I := I) (M := M) g gm)
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem psi_sub_eq
    (g gT gU : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g -
        deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gU g =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
          (psiLeft (I := I) (M := M) g gT)
          (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT -
            Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
          (psiLeft (I := I) (M := M) g gT -
            psiLeft (I := I) (M := M) g gU)
          (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU) := by
  rw [psi_eq (I := I) (M := M) g gT,
    psi_eq (I := I) (M := M) g gU,
    OperatorField.ccOperatorFieldComp_sub_right, OperatorField.operatorFieldComposition_sub_left]
  module

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem psiLeft_h2
    (g gm : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (psiLeft (I := I) (M := M) g gm) =
      covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gm g) := by
  unfold psiLeft
  rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
    covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
      RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation]

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private theorem psiLeft_sub_h2
    (g gT gU : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (psiLeft (I := I) (M := M) g gT -
          psiLeft (I := I) (M := M) g gU) =
      covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT g -
          deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gU g) := by
  rw [show psiLeft (I := I) (M := M) g gT -
      psiLeft (I := I) (M := M) g gU =
    Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT g -
          deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gU g)) by
    simp only [psiLeft]
    rw [domDomCongrSection_sub, raise_sub]]
  rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
    covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
      RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation]

private theorem psi_pair_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ P B0 B1 : ℝ,
      0 < ρ ∧ 0 ≤ P ∧ 0 ≤ B0 ∧ 0 ≤ B1 ∧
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
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let N :=
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g) ≤
          (P * (1 + A)) ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g -
            deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gU g) ≤
          (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
  obtain ⟨ρs, Cs, hρs, hCs, hsharpPair⟩ :=
    DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.sharp_pair_h2 (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨M0, M1, hM0, hM1, hmcdPair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_metricConnectionDifference_pairing_h2_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Mb, hMb, hmcdBdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.metric_connection_difference_coefficient_sobolev_two_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨Ks, hKs, hsharpBdd⟩ :=
    DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.sharp_h2_low (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 1 1 2
  let ρ : ℝ := ρs
  let R0 : ℝ := Ch * ρ
  let S0 : ℝ := Ks * (1 + R0 ^ 2)
  let Bs : ℝ := Real.sqrt S0
  let H : ℝ := Real.sqrt Ca
  let P : ℝ := H * Mb R0 * Bs
  let B0 : ℝ := 2 * H * (Bs * M0 R0)
  let B1 : ℝ := 2 * H * (Mb R0 * Cs + Bs * M1 R0 * Ch)
  have hρ : 0 < ρ := hρs
  have hR0 : 0 ≤ R0 := mul_nonneg hCh hρ.le
  have hS0 : 0 ≤ S0 :=
    mul_nonneg hKs (add_nonneg (by norm_num) (sq_nonneg R0))
  have hBs : 0 ≤ Bs := Real.sqrt_nonneg _
  have hBssq : Bs ^ 2 = S0 := by
    simpa only [Bs] using Real.sq_sqrt hS0
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hHsq : H ^ 2 = Ca := by
    simpa only [H] using Real.sq_sqrt hCa
  have hP : 0 ≤ P :=
    mul_nonneg (mul_nonneg hH (hMb R0 hR0)) hBs
  have hB0 : 0 ≤ B0 :=
    mul_nonneg (mul_nonneg (by norm_num) hH)
      (mul_nonneg hBs (hM0 R0 hR0))
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (mul_nonneg (by norm_num) hH)
      (add_nonneg
        (mul_nonneg (hMb R0 hR0) hCs)
        (mul_nonneg (mul_nonneg hBs (hM1 R0 hR0)) hCh))
  refine ⟨ρ, P, B0, B1, hρ, hP, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    hTHs hUHs A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let KT : SmoothCcTensor g 0 3 :=
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT g
  let KU : SmoothCcTensor g 0 3 :=
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gU g
  let LT : SmoothCcTensor g 1 2 :=
    psiLeft (I := I) (M := M) g gT
  let LU : SmoothCcTensor g 1 2 :=
    psiLeft (I := I) (M := M) g gU
  let ST : SmoothCcTensor g 1 1 :=
    Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT
  let SU : SmoothCcTensor g 1 1 :=
    Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU
  let XD : ℝ := M0 R0 * D3 +
    M1 R0 * (Ch * N) + M1 R0 * A * (Ch * N)
  let Z1 : ℝ := H * (Mb R0 * (1 + A)) * (Cs * N)
  let Z2 : ℝ := H * XD * Bs
  have hN : 0 ≤ N := norm_nonneg _
  have hT2 :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ R0 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * ρ) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs hCh) 2
      _ = R0 ^ 2 := rfl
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
  have hST :
      covariantJetNormSq (I := I) (M := M) g 2 ST ≤ S0 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 ST ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 T) := by
          simpa only [ST] using
            hsharpBdd gT T hT hTtie hδT_le hδT0 hδT
      _ ≤ S0 := by
        dsimp only [S0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hT2) hKs
  have hSU :
      covariantJetNormSq (I := I) (M := M) g 2 SU ≤ S0 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 SU ≤
        Ks * (1 + covariantJetNormSq (I := I) (M := M) g 2 U) := by
          simpa only [SU] using
            hsharpBdd gU U hU hUtie hδU_le hδU0 hδU
      _ ≤ S0 := by
        dsimp only [S0]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hU2) hKs
  have hSD :
      covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) ≤
        (Cs * N) ^ 2 := by
    simpa only [ST, SU, N, ρ] using
      hsharpPair gT gU T U hT hU hTtie hUtie
        hδT_le hδT0 hδT hδU_le hδU0 hδU hTHs hUHs
  have hKT :
      covariantJetNormSq (I := I) (M := M) g 2 KT ≤
        (Mb R0 * (1 + A)) ^ 2 := by
    have hraw := hmcdBdd gT T hT hTtie
      hδT_le hδT0 hδT R0 A hR0 hA hT2 hT3
    rw [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
      (I := I) (M := M) g gT g,
      covariantJetNormSq_neg (I := I) (M := M) g 2] at hraw
    simpa only [KT] using hraw
  have hLT :
      covariantJetNormSq (I := I) (M := M) g 2 LT ≤
        (Mb R0 * (1 + A)) ^ 2 := by
    rw [show covariantJetNormSq (I := I) (M := M) g 2 LT =
        covariantJetNormSq (I := I) (M := M) g 2 KT by
      simpa only [LT, KT] using
        psiLeft_h2 (I := I) (M := M) g gT]
    exact hKT
  have hKD :
      covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) ≤ XD ^ 2 := by
    have hraw := hmcdPair gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R0 A (Ch * N) D3 hR0 hA (mul_nonneg hCh hN) hD3
      hU2 hT3 hTU2 hTU3
    rw [metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
      (I := I) (M := M) g gT g,
      metricConnectionDifferenceLoweredCoefficient_eq_neg_kappa
      (I := I) (M := M) g gU g] at hraw
    have hsign : -KT - -KU = -(KT - KU) := by
      simp only [KT, KU]
      module
    rw [hsign, covariantJetNormSq_neg (I := I) (M := M) g 2] at hraw
    simpa only [XD] using hraw
  have hLD :
      covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) ≤ XD ^ 2 := by
    rw [show covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) =
        covariantJetNormSq (I := I) (M := M) g 2 (KT - KU) by
      simpa only [LT, LU, KT, KU] using
        psiLeft_sub_h2 (I := I) (M := M) g gT gU]
    exact hKD
  have hPsiT :
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g) ≤
        (P * (1 + A)) ^ 2 := by
    rw [psi_eq (I := I) (M := M) g gT]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 LT ST) ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 LT *
          covariantJetNormSq (I := I) (M := M) g 2 ST := by
            simpa only [LT, ST] using happ LT ST
      _ ≤ Ca * (Mb R0 * (1 + A)) ^ 2 * S0 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hLT hCa) hST
          (covariantJetNormSq_nonneg (I := I) (M := M) g ST)
          (mul_nonneg hCa (sq_nonneg (Mb R0 * (1 + A))))
      _ = (P * (1 + A)) ^ 2 := by
        rw [← hHsq, ← hBssq]
        simp only [P]
        ring
  have hZ1 : 0 ≤ Z1 :=
    mul_nonneg
      (mul_nonneg hH
        (mul_nonneg (hMb R0 hR0) (add_nonneg (by norm_num) hA)))
      (mul_nonneg hCs hN)
  have hXD : 0 ≤ XD :=
    add_nonneg
      (add_nonneg (mul_nonneg (hM0 R0 hR0) hD3)
        (mul_nonneg (hM1 R0 hR0) (mul_nonneg hCh hN)))
      (mul_nonneg
        (mul_nonneg (hM1 R0 hR0) hA)
        (mul_nonneg hCh hN))
  have hZ2 : 0 ≤ Z2 :=
    mul_nonneg (mul_nonneg hH hXD) hBs
  let V1 : SmoothCcTensor g 1 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 LT (ST - SU)
  let V2 : SmoothCcTensor g 1 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (LT - LU) SU
  have hV1 :
      covariantJetNormSq (I := I) (M := M) g 2 V1 ≤ Z1 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 V1 ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 LT *
          covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) := by
            simpa only [V1] using happ LT (ST - SU)
      _ ≤ Ca * (Mb R0 * (1 + A)) ^ 2 * (Cs * N) ^ 2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hLT hCa) hSD
          (covariantJetNormSq_nonneg (I := I) (M := M) g (ST - SU))
          (mul_nonneg hCa (sq_nonneg (Mb R0 * (1 + A))))
      _ = Z1 ^ 2 := by
        rw [← hHsq]
        simp only [Z1]
        ring
  have hV2 :
      covariantJetNormSq (I := I) (M := M) g 2 V2 ≤ Z2 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 V2 ≤
        Ca * covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) *
          covariantJetNormSq (I := I) (M := M) g 2 SU := by
            simpa only [V2] using happ (LT - LU) SU
      _ ≤ Ca * XD ^ 2 * S0 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hLD hCa) hSU
          (covariantJetNormSq_nonneg (I := I) (M := M) g SU)
          (mul_nonneg hCa (sq_nonneg XD))
      _ = Z2 ^ 2 := by
        rw [← hHsq, ← hBssq]
        simp only [Z2]
        ring
  refine ⟨hPsiT, ?_⟩
  rw [psi_sub_eq (I := I) (M := M) g gT gU]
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
    _ = (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
      simp only [B0, B1, Z1, Z2, XD]
      ring

private theorem twice_scaled_sq_add_scaled_sq_le
    (a b c Q : ℝ) (h : 2 * (a ^ 2 + b ^ 2) ≤ c ^ 2) :
    2 * ((a * Q) ^ 2 + (b * Q) ^ 2) ≤ (c * Q) ^ 2 := by
  calc
    2 * ((a * Q) ^ 2 + (b * Q) ^ 2) =
        (2 * (a ^ 2 + b ^ 2)) * Q ^ 2 := by ring
    _ ≤ c ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg Q)
    _ = (c * Q) ^ 2 := (mul_pow c Q 2).symm

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet14
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (Q : ℝ)
    (Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 :
      SmoothCcTensor g r s)
    (h0 : covariantJetNormSq (I := I) (M := M) g 2 Z0 ≤ Q ^ 2)
    (h1 : covariantJetNormSq (I := I) (M := M) g 2 Z1 ≤ Q ^ 2)
    (h2 : covariantJetNormSq (I := I) (M := M) g 2 Z2 ≤ Q ^ 2)
    (h3 : covariantJetNormSq (I := I) (M := M) g 2 Z3 ≤ Q ^ 2)
    (h4 : covariantJetNormSq (I := I) (M := M) g 2 Z4 ≤ Q ^ 2)
    (h5 : covariantJetNormSq (I := I) (M := M) g 2 Z5 ≤ Q ^ 2)
    (h6 : covariantJetNormSq (I := I) (M := M) g 2 Z6 ≤ Q ^ 2)
    (h7 : covariantJetNormSq (I := I) (M := M) g 2 Z7 ≤ Q ^ 2)
    (h8 : covariantJetNormSq (I := I) (M := M) g 2 Z8 ≤ Q ^ 2)
    (h9 : covariantJetNormSq (I := I) (M := M) g 2 Z9 ≤ Q ^ 2)
    (h10 : covariantJetNormSq (I := I) (M := M) g 2 Z10 ≤ Q ^ 2)
    (h11 : covariantJetNormSq (I := I) (M := M) g 2 Z11 ≤ Q ^ 2)
    (h12 : covariantJetNormSq (I := I) (M := M) g 2 Z12 ≤ Q ^ 2)
    (h13 : covariantJetNormSq (I := I) (M := M) g 2 Z13 ≤ Q ^ 2) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
          (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) + Z13) ≤
      (47 * Q) ^ 2 := by
  let A12 : SmoothCcTensor g r s := Z1 + Z2
  let A123 : SmoothCcTensor g r s := A12 - Z3
  let A1234 : SmoothCcTensor g r s := A123 - Z4
  let A12345 : SmoothCcTensor g r s := A1234 - Z5
  let A1 : SmoothCcTensor g r s := A12345 - Z6
  let A78 : SmoothCcTensor g r s := Z7 + Z8
  let A789 : SmoothCcTensor g r s := A78 - Z9
  let A78910 : SmoothCcTensor g r s := A789 - Z10
  let A7891011 : SmoothCcTensor g r s := A78910 - Z11
  let A2 : SmoothCcTensor g r s := A7891011 - Z12
  let O1 : SmoothCcTensor g r s := Z0 + A1
  let O2 : SmoothCcTensor g r s := O1 + A2
  have hA12 :
      covariantJetNormSq (I := I) (M := M) g 2 A12 ≤ (2 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A12 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 Z1 +
            covariantJetNormSq (I := I) (M := M) g 2 Z2) := by
              simpa only [A12] using
                covariantJetNormSq_add_le (I := I) (M := M) g 2 Z1 Z2
      _ ≤ 2 * (Q ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)
      _ = (2 * Q) ^ 2 := by ring
  have hA123 :
      covariantJetNormSq (I := I) (M := M) g 2 A123 ≤ (4 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A123 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A12 +
            covariantJetNormSq (I := I) (M := M) g 2 Z3) := by
              simpa only [A123] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A12 Z3
      _ ≤ 2 * ((2 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA12 h3) (by norm_num)
      _ ≤ (4 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          2 1 4 Q (by norm_num)
  have hA1234 :
      covariantJetNormSq (I := I) (M := M) g 2 A1234 ≤ (6 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A1234 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A123 +
            covariantJetNormSq (I := I) (M := M) g 2 Z4) := by
              simpa only [A1234] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A123 Z4
      _ ≤ 2 * ((4 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA123 h4) (by norm_num)
      _ ≤ (6 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          4 1 6 Q (by norm_num)
  have hA12345 :
      covariantJetNormSq (I := I) (M := M) g 2 A12345 ≤ (9 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A12345 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A1234 +
            covariantJetNormSq (I := I) (M := M) g 2 Z5) := by
              simpa only [A12345] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A1234 Z5
      _ ≤ 2 * ((6 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA1234 h5) (by norm_num)
      _ ≤ (9 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          6 1 9 Q (by norm_num)
  have hA1 :
      covariantJetNormSq (I := I) (M := M) g 2 A1 ≤ (13 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A1 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A12345 +
            covariantJetNormSq (I := I) (M := M) g 2 Z6) := by
              simpa only [A1] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A12345 Z6
      _ ≤ 2 * ((9 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA12345 h6) (by norm_num)
      _ ≤ (13 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          9 1 13 Q (by norm_num)
  have hA78 :
      covariantJetNormSq (I := I) (M := M) g 2 A78 ≤ (2 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A78 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 Z7 +
            covariantJetNormSq (I := I) (M := M) g 2 Z8) := by
              simpa only [A78] using
                covariantJetNormSq_add_le (I := I) (M := M) g 2 Z7 Z8
      _ ≤ 2 * (Q ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h7 h8) (by norm_num)
      _ = (2 * Q) ^ 2 := by ring
  have hA789 :
      covariantJetNormSq (I := I) (M := M) g 2 A789 ≤ (4 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A789 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A78 +
            covariantJetNormSq (I := I) (M := M) g 2 Z9) := by
              simpa only [A789] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A78 Z9
      _ ≤ 2 * ((2 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA78 h9) (by norm_num)
      _ ≤ (4 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          2 1 4 Q (by norm_num)
  have hA78910 :
      covariantJetNormSq (I := I) (M := M) g 2 A78910 ≤ (6 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A78910 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A789 +
            covariantJetNormSq (I := I) (M := M) g 2 Z10) := by
              simpa only [A78910] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A789 Z10
      _ ≤ 2 * ((4 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA789 h10) (by norm_num)
      _ ≤ (6 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          4 1 6 Q (by norm_num)
  have hA7891011 :
      covariantJetNormSq (I := I) (M := M) g 2 A7891011 ≤
        (9 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A7891011 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A78910 +
            covariantJetNormSq (I := I) (M := M) g 2 Z11) := by
              simpa only [A7891011] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A78910 Z11
      _ ≤ 2 * ((6 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA78910 h11) (by norm_num)
      _ ≤ (9 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          6 1 9 Q (by norm_num)
  have hA2 :
      covariantJetNormSq (I := I) (M := M) g 2 A2 ≤ (13 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 A2 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 A7891011 +
            covariantJetNormSq (I := I) (M := M) g 2 Z12) := by
              simpa only [A2] using
                DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_sub_le (I := I) (M := M) g 2 A7891011 Z12
      _ ≤ 2 * ((9 * Q) ^ 2 + Q ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA7891011 h12) (by norm_num)
      _ ≤ (13 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          9 1 13 Q (by norm_num)
  have hO1 :
      covariantJetNormSq (I := I) (M := M) g 2 O1 ≤ (19 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 O1 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 Z0 +
            covariantJetNormSq (I := I) (M := M) g 2 A1) := by
              simpa only [O1] using
                covariantJetNormSq_add_le (I := I) (M := M) g 2 Z0 A1
      _ ≤ 2 * (Q ^ 2 + (13 * Q) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h0 hA1) (by norm_num)
      _ ≤ (19 * Q) ^ 2 := by
        simpa using twice_scaled_sq_add_scaled_sq_le
          1 13 19 Q (by norm_num)
  have hO2 :
      covariantJetNormSq (I := I) (M := M) g 2 O2 ≤ (33 * Q) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 O2 ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 O1 +
            covariantJetNormSq (I := I) (M := M) g 2 A2) := by
              simpa only [O2] using
                covariantJetNormSq_add_le (I := I) (M := M) g 2 O1 A2
      _ ≤ 2 * ((19 * Q) ^ 2 + (13 * Q) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hO1 hA2) (by norm_num)
      _ ≤ (33 * Q) ^ 2 :=
        twice_scaled_sq_add_scaled_sq_le 19 13 33 Q (by norm_num)
  change covariantJetNormSq (I := I) (M := M) g 2 (O2 + Z13) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (O2 + Z13) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 O2 +
          covariantJetNormSq (I := I) (M := M) g 2 Z13) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 O2 Z13
    _ ≤ 2 * ((33 * Q) ^ 2 + Q ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hO2 h13) (by norm_num)
    _ ≤ (47 * Q) ^ 2 := by
      simpa using twice_scaled_sq_add_scaled_sq_le
        33 1 47 Q (by norm_num)

private theorem lieFirstOrderPieceSum_sub
    {V : Type*} [AddCommGroup V]
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : V) :
    (a0 + (a1 + a2 - a3 - a4 - a5 - a6) +
        (a7 + a8 - a9 - a10 - a11 - a12) + a13) -
      (b0 + (b1 + b2 - b3 - b4 - b5 - b6) +
        (b7 + b8 - b9 - b10 - b11 - b12) + b13) =
      (a0 - b0) +
        ((a1 - b1) + (a2 - b2) - (a3 - b3) -
          (a4 - b4) - (a5 - b5) - (a6 - b6)) +
        ((a7 - b7) + (a8 - b8) - (a9 - b9) -
          (a10 - b10) - (a11 - b11) - (a12 - b12)) +
        (a13 - b13) := by
  abel

private theorem lieConnectionPairingBound_expand
    (cp tb c0 c1 ch ct hw a d n : ℝ) :
    cp * (tb * (c0 * d + c1 * (ch * n) + c1 * a * (ch * n)) +
        (ct * n) * (hw * (1 + a))) =
      (cp * tb * c0) * d + (cp * (tb * c1 * ch + ct * hw)) * n +
        (cp * (tb * c1 * ch + ct * hw)) * a * n := by
  ring

private theorem lieBackgroundPairingBound_expand
    (cp tb p0 p1 ct pp a d n : ℝ) :
    cp * (tb * (p0 * d + p1 * n + p1 * a * n) +
        (ct * n) * (pp * (1 + a))) =
      (cp * tb * p0) * d + (cp * (tb * p1 + ct * pp)) * n +
        (cp * (tb * p1 + ct * pp)) * a * n := by
  ring

private theorem liePairingBound_add
    (c0 c1 p0 p1 d n a : ℝ) :
    (c0 * d + c1 * n + c1 * a * n) +
        (p0 * d + p1 * n + p1 * a * n) =
      (c0 + p0) * d + (c1 + p1) * n + (c1 + p1) * a * n := by
  ring

private theorem liePairingBound_scale
    (k b0 b1 d n a : ℝ) :
    k * (b0 * d + b1 * n + b1 * a * n) =
      (k * b0) * d + (k * b1) * n + (k * b1) * a * n := by
  ring

theorem deTurckLieFirstOrder_pairing_h2_bound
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
          (ccTensorBilinSymm (I := I) g U) δ),
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let D2 :=
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g -
            deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g) ≤
        (B0 * D3 + B1 * D2 + B1 * A * D2) ^ 2 := by
  obtain ⟨ρt, Ct, hρt, hCt, htracePair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, Tb, hρb, hTb, htraceBdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρp, Pp, P0, P1, hρp, hPp, hP0, hP1, hpsi⟩ :=
    psi_pair_h2 (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨C0, C1, hC0, hC1, hconn⟩ :=
    exists_connectionSecondOrder_difference_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Kw, hKw, hconnBdd⟩ :=
    wXi_h2_low (I := I) (M := M) g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp, hpiece⟩ :=
    exists_deTurckLieTracePiece_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let ρ : ℝ := min ρt (min ρb ρp)
  let R0 : ℝ := Ch * ρ
  let Hw : ℝ := Real.sqrt Kw
  let LC0 : ℝ := Cp * Tb * C0 R0
  let LC1 : ℝ := Cp * (Tb * C1 R0 * Ch + Ct * Hw)
  let LP0 : ℝ := Cp * Tb * P0
  let LP1 : ℝ := Cp * (Tb * P1 + Ct * Pp)
  let B0 : ℝ := 47 * (LC0 + LP0)
  let B1 : ℝ := 47 * (LC1 + LP1)
  have hρ : 0 < ρ := lt_min hρt (lt_min hρb hρp)
  have hR0 : 0 ≤ R0 := mul_nonneg hCh hρ.le
  have hHw : 0 ≤ Hw := Real.sqrt_nonneg _
  have hHwsq : Hw ^ 2 = Kw := by
    exact Real.sq_sqrt hKw
  have hLC0 : 0 ≤ LC0 :=
    mul_nonneg (mul_nonneg hCp hTb) (hC0 R0 hR0)
  have hLC1 : 0 ≤ LC1 :=
    mul_nonneg hCp
      (add_nonneg
        (mul_nonneg (mul_nonneg hTb (hC1 R0 hR0)) hCh)
        (mul_nonneg hCt hHw))
  have hLP0 : 0 ≤ LP0 := mul_nonneg (mul_nonneg hCp hTb) hP0
  have hLP1 : 0 ≤ LP1 :=
    mul_nonneg hCp
      (add_nonneg (mul_nonneg hTb hP1) (mul_nonneg hCt hPp))
  have hB0 : 0 ≤ B0 :=
    mul_nonneg (by norm_num) (add_nonneg hLC0 hLP0)
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (by norm_num) (add_nonneg hLC1 hLP1)
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hTHs hUHs
    A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let CT : SmoothCcTensor g 1 2 := ConnectionDifference.connectionDifferenceSection (I := I) gT g
  let CU : SmoothCcTensor g 1 2 := ConnectionDifference.connectionDifferenceSection (I := I) gU g
  let PT : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g
  let PU : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gU g
  let XC : ℝ := C0 R0 * D3 +
    C1 R0 * (Ch * N) + C1 R0 * A * (Ch * N)
  let XP : ℝ := P0 * D3 + P1 * N + P1 * A * N
  let YC : ℝ := Cp *
    (Tb * XC + (Ct * N) * (Hw * (1 + A)))
  let YP : ℝ := Cp *
    (Tb * XP + (Ct * N) * (Pp * (1 + A)))
  have hN : 0 ≤ N := norm_nonneg _
  have hTHst : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρt := hTHs.trans (min_le_left _ _)
  have hUHst : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρt := hUHs.trans (min_le_left _ _)
  have hTHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρb :=
    hTHs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρb :=
    hUHs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTHsp : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρp :=
    hTHs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hUHsp : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρp :=
    hUHs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hT2 :
      covariantJetNormSq (I := I) (M := M) g 2 T ≤ R0 ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
          (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * ρ) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs hCh) 2
      _ = R0 ^ 2 := rfl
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
  have hTrU : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieTraceCoeff (I := I) (M := M) g gU σ) ≤
        Tb ^ 2 := by
    intro σ
    rw [deTurckLieTraceCoeff_eq_reindexCoefficientInputSlots_pureTrace (I := I) (M := M) g gU σ,
      covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M)]
    exact htraceBdd U gU hUtie hUHsb
  have hTrD : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
            deTurckLieTraceCoeff (I := I) (M := M) g gU σ) ≤
        (Ct * N) ^ 2 := by
    intro σ
    have heq :
        deTurckLieTraceCoeff (I := I) (M := M) g gT σ -
            deTurckLieTraceCoeff (I := I) (M := M) g gU σ =
          Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 4 2
            (pureTrace (I := I) (M := M) g gT 2 -
              pureTrace (I := I) (M := M) g gU 2) σ := by
      rw [deTurckLieTraceCoeff_eq_reindexCoefficientInputSlots_pureTrace (I := I) (M := M) g gT σ,
        deTurckLieTraceCoeff_eq_reindexCoefficientInputSlots_pureTrace (I := I) (M := M) g gU σ,
        reindex_sub_c1 (I := I) (M := M) g 4 2]
    rw [heq, covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M)]
    exact htracePair T U gT gU hTtie hUtie hTHst hUHst
  have hCT :
      covariantJetNormSq (I := I) (M := M) g 2 CT ≤
        (Hw * (1 + A)) ^ 2 := by
    rw [show covariantJetNormSq (I := I) (M := M) g 2 CT =
        covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) by
      simpa only [CT] using
        connectionSecondOrder_covariantJetNormSq_two_bound (I := I) (M := M) g gT]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (metricLoweredConnectionDifference (I := I) (M := M) g gT g) ≤
        Kw * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) :=
          hconnBdd gT T hT hTtie hδ_le hδ0 hδT
      _ ≤ Kw * (1 + A ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hT3) hKw
      _ = Hw ^ 2 * (1 + A ^ 2) := by rw [hHwsq]
      _ ≤ Hw ^ 2 * (1 + A) ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [one_pow] using
            Analysis.sq_add_sq_le_sq_add_of_nonneg zero_le_one hA) (sq_nonneg Hw)
      _ = (Hw * (1 + A)) ^ 2 := (mul_pow Hw (1 + A) 2).symm
  have hCD :
      covariantJetNormSq (I := I) (M := M) g 2 (CT - CU) ≤ XC ^ 2 := by
    exact hconn gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU
        R0 A (Ch * N) D3 hR0 hA (mul_nonneg hCh hN) hD3
        hU2 hT3 hTU2 hTU3
  have hPsiRaw := hpsi gT gU T U hT hU hTtie hUtie
    hδ_le hδ0 hδT hδ_le hδ0 hδU
    hTHsp hUHsp A D3 hA hD3 hT3 hTU3
  have hPT :
      covariantJetNormSq (I := I) (M := M) g 2 PT ≤
        (Pp * (1 + A)) ^ 2 := by
    exact hPsiRaw.1
  have hPD :
      covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤ XP ^ 2 := by
    exact hPsiRaw.2
  have hXC : 0 ≤ XC :=
    add_nonneg
      (add_nonneg (mul_nonneg (hC0 R0 hR0) hD3)
        (mul_nonneg (hC1 R0 hR0) (mul_nonneg hCh hN)))
      (mul_nonneg
        (mul_nonneg (hC1 R0 hR0) hA)
        (mul_nonneg hCh hN))
  have hXP : 0 ≤ XP :=
    add_nonneg
      (add_nonneg (mul_nonneg hP0 hD3) (mul_nonneg hP1 hN))
      (mul_nonneg (mul_nonneg hP1 hA) hN)
  have hYC : 0 ≤ YC :=
    mul_nonneg hCp
      (add_nonneg (mul_nonneg hTb hXC)
        (mul_nonneg (mul_nonneg hCt hN)
          (mul_nonneg hHw (add_nonneg zero_le_one hA))))
  have hYP : 0 ≤ YP :=
    mul_nonneg hCp
      (add_nonneg (mul_nonneg hTb hXP)
        (mul_nonneg (mul_nonneg hCt hN)
          (mul_nonneg hPp (add_nonneg zero_le_one hA))))
  have hConnPiece : ∀ (σ : Equiv.Perm (Fin 4))
      (r : Equiv.Perm (Fin 3)),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieFirstOrderPiece (I := I) (M := M) g gT σ r CT -
            lieFirstOrderPiece (I := I) (M := M) g gU σ r CU) ≤
        YC ^ 2 := by
    intro σ r
    exact hpiece gT gU σ r CT CU
        Tb (Ct * N) (Hw * (1 + A)) XC
        hTb (mul_nonneg hCt hN)
        (mul_nonneg hHw (add_nonneg zero_le_one hA)) hXC
        (hTrU σ) (hTrD σ) hCT hCD
  have hPsiPiece : ∀ (σ : Equiv.Perm (Fin 4))
      (r : Equiv.Perm (Fin 3)),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieFirstOrderPiece (I := I) (M := M) g gT σ r PT -
            lieFirstOrderPiece (I := I) (M := M) g gU σ r PU) ≤
        YP ^ 2 := by
    intro σ r
    exact hpiece gT gU σ r PT PU
        Tb (Ct * N) (Pp * (1 + A)) XP
        hTb (mul_nonneg hCt hN)
        (mul_nonneg hPp (add_nonneg zero_le_one hA)) hXP
        (hTrU σ) (hTrD σ) hPT hPD
  have hBackgroundPiece : ∀ (σ : Equiv.Perm (Fin 4))
      (r : Equiv.Perm (Fin 3)),
      covariantJetNormSq (I := I) (M := M) g 2
          (lieFirstOrderPiece (I := I) (M := M) g gT σ r
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g gT g) -
            lieFirstOrderPiece (I := I) (M := M) g gU σ r
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g gU g)) ≤
        YC ^ 2 := by
    intro σ r
    simpa only [CT, CU, RicciDeTurck.ConnectionDifference.OrderOne.bgCcEqConn (I := I) (M := M)] using
      hConnPiece σ r
  let Z0 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g gT g) -
      lieFirstOrderPiece (I := I) (M := M) g gU RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g gU g)
  let Z1 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaA
        (Equiv.refl (Fin 3)) CT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaA
        (Equiv.refl (Fin 3)) CU
  let Z2 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaA
        (Equiv.refl (Fin 3)) PT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaA
        (Equiv.refl (Fin 3)) PU
  let Z3 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        (Equiv.refl (Fin 3)) CT -
      lieFirstOrderPiece (I := I) (M := M) g gU RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        (Equiv.refl (Fin 3)) CU
  let Z4 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaD
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation CT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaD
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation CU
  let Z5 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT (Equiv.refl (Fin 4))
        RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm CT -
      lieFirstOrderPiece (I := I) (M := M) g gU (Equiv.refl (Fin 4))
        RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm CU
  let Z6 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm
        (Equiv.refl (Fin 3)) CT -
      lieFirstOrderPiece (I := I) (M := M) g gU RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm
        (Equiv.refl (Fin 3)) CU
  let Z7 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) CT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) CU
  let Z8 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) PT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) PU
  let Z9 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
        (Equiv.refl (Fin 3)) CT -
      lieFirstOrderPiece (I := I) (M := M) g gU Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
        (Equiv.refl (Fin 3)) CU
  let Z10 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaDSwap
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation CT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaDSwap
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation CU
  let Z11 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation
        RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm CT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation
        RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm CU
  let Z12 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123
        (Equiv.refl (Fin 3)) CT -
      lieFirstOrderPiece (I := I) (M := M) g gU RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123
        (Equiv.refl (Fin 3)) CU
  let Z13 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT (Equiv.refl (Fin 4))
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation CT -
      lieFirstOrderPiece (I := I) (M := M) g gU (Equiv.refl (Fin 4))
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation CU
  let Q : ℝ := YC + YP
  have hQ : 0 ≤ Q := add_nonneg hYC hYP
  have hCQ : YC ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ hYC (le_add_of_nonneg_right hYP) 2
  have hPQ : YP ^ 2 ≤ Q ^ 2 :=
    pow_le_pow_left₀ hYP (le_add_of_nonneg_left hYC) 2
  have hZ0 :
      covariantJetNormSq (I := I) (M := M) g 2 Z0 ≤ Q ^ 2 :=
    (hBackgroundPiece RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation).trans hCQ
  have hZ1 :
      covariantJetNormSq (I := I) (M := M) g 2 Z1 ≤ Q ^ 2 :=
    (hConnPiece lieFirstOrderSigmaA (Equiv.refl (Fin 3))).trans hCQ
  have hZ2 :
      covariantJetNormSq (I := I) (M := M) g 2 Z2 ≤ Q ^ 2 :=
    (hPsiPiece lieFirstOrderSigmaA (Equiv.refl (Fin 3))).trans hPQ
  have hZ3 :
      covariantJetNormSq (I := I) (M := M) g 2 Z3 ≤ Q ^ 2 :=
    (hConnPiece RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))).trans hCQ
  have hZ4 :
      covariantJetNormSq (I := I) (M := M) g 2 Z4 ≤ Q ^ 2 :=
    (hConnPiece lieFirstOrderSigmaD RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation).trans hCQ
  have hZ5 :
      covariantJetNormSq (I := I) (M := M) g 2 Z5 ≤ Q ^ 2 :=
    (hConnPiece (Equiv.refl (Fin 4)) RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm).trans hCQ
  have hZ6 :
      covariantJetNormSq (I := I) (M := M) g 2 Z6 ≤ Q ^ 2 :=
    (hConnPiece RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3))).trans hCQ
  have hZ7 :
      covariantJetNormSq (I := I) (M := M) g 2 Z7 ≤ Q ^ 2 :=
    (hConnPiece lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))).trans hCQ
  have hZ8 :
      covariantJetNormSq (I := I) (M := M) g 2 Z8 ≤ Q ^ 2 :=
    (hPsiPiece lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))).trans hPQ
  have hZ9 :
      covariantJetNormSq (I := I) (M := M) g 2 Z9 ≤ Q ^ 2 :=
    (hConnPiece Analysis.Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))).trans hCQ
  have hZ10 :
      covariantJetNormSq (I := I) (M := M) g 2 Z10 ≤ Q ^ 2 :=
    (hConnPiece lieFirstOrderSigmaDSwap RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation).trans hCQ
  have hZ11 :
      covariantJetNormSq (I := I) (M := M) g 2 Z11 ≤ Q ^ 2 :=
    (hConnPiece lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm).trans hCQ
  have hZ12 :
      covariantJetNormSq (I := I) (M := M) g 2 Z12 ≤ Q ^ 2 :=
    (hConnPiece RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (Equiv.refl (Fin 3))).trans hCQ
  have hZ13 :
      covariantJetNormSq (I := I) (M := M) g 2 Z13 ≤ Q ^ 2 :=
    (hConnPiece (Equiv.refl (Fin 4)) RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation).trans hCQ
  have hdecomp :
      deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g -
          deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g =
        Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
          (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) + Z13 := by
    rw [deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum
        (I := I) (M := M) g gT g,
      deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum
        (I := I) (M := M) g gU g]
    exact lieFirstOrderPieceSum_sub
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hYCeq :
      YC = LC0 * D3 + LC1 * N + LC1 * A * N := by
    exact lieConnectionPairingBound_expand
      Cp Tb (C0 R0) (C1 R0) Ch Ct Hw A D3 N
  have hYPeq :
      YP = LP0 * D3 + LP1 * N + LP1 * A * N := by
    exact lieBackgroundPairingBound_expand
      Cp Tb P0 P1 Ct Pp A D3 N
  rw [hdecomp]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Z0 + (Z1 + Z2 - Z3 - Z4 - Z5 - Z6) +
          (Z7 + Z8 - Z9 - Z10 - Z11 - Z12) + Z13) ≤
      (47 * Q) ^ 2 :=
        jet14 (I := I) (M := M) g Q
          Z0 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13
          hZ0 hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 hZ7 hZ8 hZ9 hZ10 hZ11 hZ12 hZ13
    _ = (47 * ((LC0 + LP0) * D3 +
          (LC1 + LP1) * N + (LC1 + LP1) * A * N)) ^ 2 := by
      exact congrArg (fun x : ℝ => (47 * x) ^ 2)
        ((congrArg₂ (fun x y : ℝ => x + y) hYCeq hYPeq).trans
          (liePairingBound_add LC0 LC1 LP0 LP1 D3 N A))
    _ = (B0 * D3 + B1 * N + B1 * A * N) ^ 2 := by
      exact congrArg (fun x : ℝ => x ^ 2)
        (liePairingBound_scale 47 (LC0 + LP0) (LC1 + LP1) D3 N A)
end DifferentialGeometry.Analysis.Sobolev

end
