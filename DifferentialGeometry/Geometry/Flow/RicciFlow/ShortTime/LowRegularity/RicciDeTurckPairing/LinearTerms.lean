module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds

public import DifferentialGeometry.Analysis.Estimates.QuarticInterpolation
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.Lipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.KoszulCovectorCoefficient
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.BilinearSlotInsertionBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.LowOrderDecomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.LowOrderDecompositionInner
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.InteriorProductJetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.VectorField.L2JetBound
public import DifferentialGeometry.Geometry.Operator.Tensor.SlotPassZero
public import Mathlib.Algebra.Order.GroupWithZero.Basic
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedCoreIdentity

@[expose] public section


section

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity

open DifferentialGeometry.Analysis (quartic_product_sum_le_interpolation_square
  one_le_one_add_pow_four pow_four_le_one_add_pow_four sq_le_one_add_pow_four
  sq_add_sq_le_sq_add_of_nonneg three_term_sq_le_weighted_product)
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.OperatorField.Defs.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_covariantTerm : CompleteSpace E :=
  FiniteDimensional.completeSpace ℝ E

private local instance (x : M) :
    ContinuousAdd (TangentSpace I x →L[ℝ] TangentSpace I x) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd

theorem exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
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
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (_hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D2 D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT -
            connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gU) ≤
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ := LowRegularity.Solution.lieOmega_pair_h2 (I := I) (M := M) hDim g
  exact ⟨B0, B1, hB0, hB1,
    fun gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU hδZ
      R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3 =>
      hpair gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU hδZ
        R A D2 D3 hR hA hD2 hD3 hT2 hU2 hT3 hTU2 hTU3⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covariantJetNormSq_connectionDifferenceQuadraticCurvatureTerm_decomposition_le
    (g : SmoothRiemannianMetric I M)
    (X Y : SmoothCcTensor g 0 4) {K : ℝ}
    (hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ K)
    (hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ K) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) X + X +
          Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g RicciLinearization.PalatiniDecomposition.bilinearSlotInsertionCoefficientReindexPermFour Y +
          Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 2) Y +
          Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g lrPermB Y +
          Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g lrPermC Y) ≤ 94 * K :=
  covariantJetNormSq_sum_six_le (I := I) (M := M) g 2 _ _ _ _ _ _
    (by rw [covariantJetNormSq_domDomCongrSection]; exact hX) hX
    (by rw [covariantJetNormSq_domDomCongrSection]; exact hY) (by rw [covariantJetNormSq_domDomCongrSection]; exact hY)
    (by rw [covariantJetNormSq_domDomCongrSection]; exact hY) (by rw [covariantJetNormSq_domDomCongrSection]; exact hY)

theorem exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M),
        covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 2
                (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                  (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gm)) *
              covariantJetNormSq (I := I) (M := M) g 2
                (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gm)) := by
  obtain ⟨Ca, hCa, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  refine ⟨94 * Ca, by positivity, ?_⟩
  intro gm
  have hQB : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gm) ≤
      Ca * (covariantJetNormSq (I := I) (M := M) g 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gm)) *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gm)) := by
    rw [connectionDifferenceQuadraticPairedTensor]
    refine (happ _ _).trans (le_of_eq ?_)
    ring
  have hQA : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gm) ≤
      Ca * (covariantJetNormSq (I := I) (M := M) g 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gm)) *
          covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gm)) := by
    rw [connectionDifferenceQuadraticComposedTensor]
    refine (happ _ _).trans (le_of_eq ?_)
    rw [covariantJetNormSq_domDomCongrSection]
    ring
  rw [connectionDifferenceQuadraticCurvatureTerm]
  refine (covariantJetNormSq_connectionDifferenceQuadraticCurvatureTerm_decomposition_le (I := I) (M := M) g _ _ hQB hQA).trans (le_of_eq ?_)
  ring

theorem exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M),
        covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gT -
              connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gU) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 2
                  (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) *
                covariantJetNormSq (I := I) (M := M) g 2
                  (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT -
                    connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gU) +
              covariantJetNormSq (I := I) (M := M) g 2
                  (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
                    bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) *
                covariantJetNormSq (I := I) (M := M) g 2
                  (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT)) := by
  obtain ⟨Ca, hCa, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  refine ⟨188 * Ca, by positivity, ?_⟩
  intro gT gU
  have hQBd : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gU) ≤
      2 * Ca * (covariantJetNormSq (I := I) (M := M) g 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT -
                connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gU) +
          covariantJetNormSq (I := I) (M := M) g 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                  (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
                bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                  (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT)) := by
    rw [connectionDifferenceQuadraticPairedTensor_sub_eq]
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    have e1 := happ
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
        (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU))
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT -
        connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gU)
    have e2 := happ
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
        bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU))
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT)
    linarith
  have hQAd : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gU) ≤
      2 * Ca * (covariantJetNormSq (I := I) (M := M) g 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT -
                connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gU) +
          covariantJetNormSq (I := I) (M := M) g 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                  (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
                bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
                  (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) *
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT)) := by
    rw [connectionDifferenceQuadraticComposedTensor_sub_eq]
    refine (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _).trans ?_
    have e1 := happ
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
        (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU))
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 3) 1)
        (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT -
          connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gU))
    have e2 := happ
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
        bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU))
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 3) 1)
        (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gT))
    rw [covariantJetNormSq_domDomCongrSection] at e1
    rw [covariantJetNormSq_domDomCongrSection] at e2
    linarith
  have hsplit : connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gT -
      connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gU =
      Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1)
          (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gU) +
        (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g gU) +
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g RicciLinearization.PalatiniDecomposition.bilinearSlotInsertionCoefficientReindexPermFour
          (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gU) +
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 2)
          (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gU) +
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g lrPermB
          (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gU) +
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g lrPermC
          (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gT - connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g gU) := by
    simp only [connectionDifferenceQuadraticCurvatureTerm, connectionDifferenceQuadraticCurvatureTerm, connectionDifferenceQuadraticPairedTensor,
      connectionDifferenceQuadraticPairedTensor, connectionDifferenceQuadraticComposedTensor, connectionDifferenceQuadraticComposedTensor, Analysis.Sobolev.domDomCongrSection_sub]
    abel_nf
  rw [hsplit]
  refine (covariantJetNormSq_connectionDifferenceQuadraticCurvatureTerm_decomposition_le (I := I) (M := M) g _ _ hQBd hQAd).trans (le_of_eq ?_)
  ring

theorem exists_deTurckLieCovariantDerivativeRemainderTensor_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s) ≤
        D R * (1 + A) ^ 4 := by
  obtain ⟨Cc, hCc, hcurv⟩ := exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Cq, hCq, hquad⟩ := exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Bs, hBs, harmb⟩ := exists_bilinearSlotInsertionCoefficient_deTurckLieConnectionDifferenceDerivativeConnTermPt_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bt, hBt, hhatb⟩ := exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  let D : ℝ → ℝ := fun R =>
    2 * Cc + 2 * Cq * ((fr * Bs R) ^ 2 * (Bt R) ^ 2)
  refine ⟨D, ?_, ?_⟩
  · intro R hR
    have h1 : (0 : ℝ) ≤ 2 * Cq * ((fr * Bs R) ^ 2 * (Bt R) ^ 2) :=
      mul_nonneg (by linarith) (by positivity)
    simp only [D]
    linarith
  intro T hT δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gm : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgm
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hs2 : s ^ 2 ≤ (1 : ℝ) := (sq_le_one_iff₀ hs.1).mpr hs.2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hT x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgm, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
    rw [hcP, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
  have hCF : covariantJetNormSq (I := I) (M := M) g 2
      (riemannCurvatureCoefficientField (I := I) (M := M) g T) ≤ Cc * A ^ 2 :=
    (hcurv T).trans (mul_le_mul_of_nonneg_left
      ((Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (2 : ℕ) ≤ 3) T).trans hT3)
      hCc)
  have harm : covariantJetNormSq (I := I) (M := M) g 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
        (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gm)) ≤ (fr * Bs R * A) ^ 2 :=
    harmb gm P hPsymm hPtie hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3
  have hhat : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gm) ≤ (Bt R * A) ^ 2 :=
    hhatb gm P hPsymm hPtie hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3
  have hQF : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm) ≤
      Cq * ((fr * Bs R * A) ^ 2 * (Bt R * A) ^ 2) :=
    (hquad gm).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul harm hhat (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (sq_nonneg _)) hCq)
  have hdecomp : deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s =
      (-(s / 2) : ℝ) • riemannCurvatureCoefficientField (I := I) (M := M) g T +
        (-1 : ℝ) • connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm := by
    rw [hgm, deTurckLieCovariantDerivativeRemainderTensor_eq (I := I) (M := M) g T hδT hδZ s]
    module
  have hs22 : (s / 2) ^ 2 ≤ 1 := LowRegularity.Solution.div_two_sq_le_one_of_nonneg_of_le_one hs.1 hs.2
  have hu0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (riemannCurvatureCoefficientField (I := I) (M := M) g T) := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hfin : 2 * (Cc * A ^ 2 +
      Cq * ((fr * Bs R * A) ^ 2 * (Bt R * A) ^ 2)) ≤ D R * (1 + A) ^ 4 := by
    have e1 : Cc * A ^ 2 ≤ Cc * (1 + A) ^ 4 :=
      mul_le_mul_of_nonneg_left (sq_le_one_add_pow_four hA) hCc
    have e2 : Cq * ((fr * Bs R * A) ^ 2 * (Bt R * A) ^ 2) ≤
        Cq * ((fr * Bs R) ^ 2 * (Bt R) ^ 2 * (1 + A) ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ hCq
      have hre : (fr * Bs R * A) ^ 2 * (Bt R * A) ^ 2 =
          (fr * Bs R) ^ 2 * (Bt R) ^ 2 * A ^ 4 := by ring
      rw [hre]
      exact mul_le_mul_of_nonneg_left (pow_four_le_one_add_pow_four hA)
        (by positivity)
    have heq : D R * (1 + A) ^ 4 =
        2 * (Cc * (1 + A) ^ 4) +
          2 * (Cq * ((fr * Bs R) ^ 2 * (Bt R) ^ 2 * (1 + A) ^ 4)) := by
      simp only [D]
      ring
    rw [heq]
    linarith
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s) =
      covariantJetNormSq (I := I) (M := M) g 2
        ((-(s / 2) : ℝ) • riemannCurvatureCoefficientField (I := I) (M := M) g T +
          (-1 : ℝ) • connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm) := by
      rw [hdecomp]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2
          ((-(s / 2) : ℝ) • riemannCurvatureCoefficientField (I := I) (M := M) g T) +
        covariantJetNormSq (I := I) (M := M) g 2
          ((-1 : ℝ) • connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm)) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ = 2 * ((-(s / 2)) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (riemannCurvatureCoefficientField (I := I) (M := M) g T) +
        (-1 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm)) := by
      rw [Analysis.Sobolev.covariantJetNormSq_smul, Analysis.Sobolev.covariantJetNormSq_smul]
    _ ≤ 2 * (Cc * A ^ 2 +
        Cq * ((fr * Bs R * A) ^ 2 * (Bt R * A) ^ 2)) := by
      have h1 : (-(s / 2)) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (riemannCurvatureCoefficientField (I := I) (M := M) g T) ≤ Cc * A ^ 2 := by
        have hle : (-(s / 2)) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (riemannCurvatureCoefficientField (I := I) (M := M) g T) ≤
            1 * covariantJetNormSq (I := I) (M := M) g 2
              (riemannCurvatureCoefficientField (I := I) (M := M) g T) := by
          have hss : (-(s / 2)) ^ 2 = (s / 2) ^ 2 := by ring
          rw [hss]
          exact mul_le_mul_of_nonneg_right hs22 hu0
        rw [one_mul] at hle
        exact hle.trans hCF
      have h2 : (-1 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm) ≤
          Cq * ((fr * Bs R * A) ^ 2 * (Bt R * A) ^ 2) := by
        have hvv : ((-1 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm)) =
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gm) := by ring
        rw [hvv]
        exact hQF
      linarith
    _ ≤ D R * (1 + A) ^ 4 := hfin

theorem exists_deTurckLieCovariantDerivativeRemainderTensor_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
            deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s) ≤
        C R * ((1 + A) ^ 4 * D3 ^ 2) := by
  obtain ⟨Cc, hCc, hcurv⟩ := exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Cq, hCq, hquadp⟩ := exists_connectionDifferenceQuadraticCurvatureTerm_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Bs, hBs, harmb⟩ := exists_bilinearSlotInsertionCoefficient_deTurckLieConnectionDifferenceDerivativeConnTermPt_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bt, hBt, hhatb⟩ := exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨A0, A1, hA0, hA1, harmp⟩ := DifferentialGeometry.Analysis.Spectral.exists_bilinearSlotInsertionCoefficient_connectionDifferenceEndomorphism_jet_two_difference_bound (I := I) (M := M) hDim g
  obtain ⟨W0, W1, hW0, hW1, hhatp⟩ := exists_connectionDifferenceMetricLoweredTensor_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  let Mh : ℝ → ℝ := fun R => 2 * (W0 R + W1 R) ^ 2 + 2 * (W1 R) ^ 2
  let Ma : ℝ → ℝ := fun R =>
    2 * (fr * A0 R + fr * A1 R) ^ 2 + 2 * (fr * A1 R) ^ 2
  let Kq : ℝ → ℝ := fun R =>
    (fr * Bs R) ^ 2 * Mh R + Ma R * (Bt R) ^ 2
  let C : ℝ → ℝ := fun R => 2 * Cc + 2 * (Cq * Kq R)
  have hMh : ∀ R : ℝ, 0 ≤ R → 0 ≤ Mh R := fun R hR => by
    simp only [Mh]
    positivity
  have hMa : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ma R := fun R hR => by
    simp only [Ma]
    positivity
  have hKq : ∀ R : ℝ, 0 ≤ R → 0 ≤ Kq R := fun R hR => by
    have h1 : (0 : ℝ) ≤ (fr * Bs R) ^ 2 * Mh R :=
      mul_nonneg (sq_nonneg _) (hMh R hR)
    have h2 : (0 : ℝ) ≤ Ma R * (Bt R) ^ 2 :=
      mul_nonneg (hMa R hR) (sq_nonneg _)
    simp only [Kq]
    linarith
  refine ⟨C, ?_, ?_⟩
  · intro R hR
    have h1 : (0 : ℝ) ≤ Cq * Kq R := mul_nonneg hCq (hKq R hR)
    simp only [C]
    linarith
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ R A D3 hR hA hD3
    hT2 hU2 hT3 hU3 hTU3 s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hs2 : s ^ 2 ≤ (1 : ℝ) := (sq_le_one_iff₀ hs.1).mpr hs.2
  have hPsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u := by
    intro x u v
    simp only [hcP, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hT x u v
  have hQsymm : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g Q x u v =
        ccTensorBilin (I := I) g Q x v u := by
    intro x u v
    simp only [hcQ, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorModel_smul,
      smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℝ => s * z)
    simpa only [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply] using hU x u v
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
  have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g T 0 hδT hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcP, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hδQ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g Q) δ := by
    intro x u v
    have hraw := convexPerturbation_gFibreOpBound_abs
      (I := I) g U 0 hδU hδZ s x u v
    have heq : |1 - s| * δ + |s| * δ = δ := by
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
        abs_of_nonneg hs.1]
      ring
    simpa only [hcQ, convexPerturbation, smul_zero, zero_add, heq] using hraw
  have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 := by
    rw [hcP, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g T) hs2).trans hT2
  have hQ2 : covariantJetNormSq (I := I) (M := M) g 2 Q ≤ R ^ 2 := by
    rw [hcQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g U) hs2).trans hU2
  have hP3 : covariantJetNormSq (I := I) (M := M) g 3 P ≤ A ^ 2 := by
    rw [hcP, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T) hs2).trans hT3
  have hQ3 : covariantJetNormSq (I := I) (M := M) g 3 Q ≤ A ^ 2 := by
    rw [hcQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g U) hs2).trans hU3
  have hPQ3 : covariantJetNormSq (I := I) (M := M) g 3 (P - Q) ≤ D3 ^ 2 := by
    have hPQ : P - Q = s • (T - U) := by rw [hcP, hcQ, smul_sub]
    rw [hPQ, Analysis.Sobolev.covariantJetNormSq_smul]
    exact (mul_le_of_le_one_left
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g (T - U)) hs2).trans hTU3
  have hPQ2 : covariantJetNormSq (I := I) (M := M) g 2 (P - Q) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (2 : ℕ) ≤ 3) (P - Q)).trans hPQ3
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D3 ^ 2 :=
    (Analysis.Sobolev.covariantJetNormSq_mono (I := I) (M := M) g (by norm_num : (2 : ℕ) ≤ 3) (T - U)).trans hTU3
  set pl2 : ℝ := (1 + A) ^ 2 with hpl2
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    have h1 : (1 : ℝ) ^ 2 + A ^ 2 ≤ (1 + A) ^ 2 :=
      sq_add_sq_le_sq_add_of_nonneg zero_le_one hA
    nlinarith only [h1, sq_nonneg A]
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hplA2 : A ^ 2 ≤ pl2 := by
    rw [hpl2]
    have h1 : (1 : ℝ) ^ 2 + A ^ 2 ≤ (1 + A) ^ 2 :=
      sq_add_sq_le_sq_add_of_nonneg zero_le_one hA
    nlinarith only [h1, sq_nonneg A]
  have hd0 : (0 : ℝ) ≤ D3 ^ 2 := sq_nonneg _
  have hquart : pl2 * (pl2 * D3 ^ 2) = (1 + A) ^ 4 * D3 ^ 2 := by
    rw [hpl2]
    ring
  have hCFd : covariantJetNormSq (I := I) (M := M) g 2
      (riemannCurvatureCoefficientField (I := I) (M := M) g T -
        riemannCurvatureCoefficientField (I := I) (M := M) g U) ≤ Cc * D3 ^ 2 := by
    rw [riemannCurvatureCoefficientField_sub]
    exact (hcurv (T - U)).trans (mul_le_mul_of_nonneg_left hTU2 hCc)
  have harmU : covariantJetNormSq (I := I) (M := M) g 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
        (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gmU)) ≤ (fr * Bs R * A) ^ 2 :=
    harmb gmU Q hQsymm hQtie hδ_le hδ0 hδQ hδZ R A hR hA hQ2 hQ3
  have hhatT : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gmT) ≤ (Bt R * A) ^ 2 :=
    hhatb gmT P hPsymm hPtie hδ_le hδ0 hδP hδZ R A hR hA hP2 hP3
  have hhatD : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gmT -
        connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gmU) ≤ Mh R * (pl2 * D3 ^ 2) := by
    refine (hhatp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδQ hδZ R A D3 D3 hR hA hD3 hD3
      hP2 hQ2 hP3 hPQ2 hPQ3).trans ?_
    exact three_term_sq_le_weighted_product hpl21 hplA2 hd0 le_rfl
  have harmD : covariantJetNormSq (I := I) (M := M) g 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gmT) -
        bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gmU)) ≤
      Ma R * (pl2 * D3 ^ 2) := by
    refine (harmp gmT gmU P Q hPsymm hQsymm hPtie hQtie
      hδ_le hδ0 hδP hδQ R A D3 D3 hR hA hD3 hD3
      hQ2 hP3 hPQ2 hPQ3).trans ?_
    exact three_term_sq_le_weighted_product hpl21 hplA2 hd0 le_rfl
  have hQFd : covariantJetNormSq (I := I) (M := M) g 2
      (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
        connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU) ≤
      Cq * Kq R * ((1 + A) ^ 4 * D3 ^ 2) := by
    refine (hquadp gmT gmU).trans ?_
    have e1 : covariantJetNormSq (I := I) (M := M) g 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gmU)) *
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gmT -
            connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gmU) ≤
        (fr * Bs R) ^ 2 * Mh R * ((1 + A) ^ 4 * D3 ^ 2) := by
      have hstep := mul_le_mul harmU hhatD
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _) (sq_nonneg _)
      refine hstep.trans ?_
      have hre : (fr * Bs R * A) ^ 2 * (Mh R * (pl2 * D3 ^ 2)) =
          (fr * Bs R) ^ 2 * Mh R * (A ^ 2 * (pl2 * D3 ^ 2)) := by ring
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (sq_nonneg _) (hMh R hR))
      rw [← hquart]
      exact mul_le_mul_of_nonneg_right hplA2
        (mul_nonneg hpl20 hd0)
    have e2 : covariantJetNormSq (I := I) (M := M) g 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gmT) -
          bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gmU)) *
        covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g gmT) ≤
        Ma R * (Bt R) ^ 2 * ((1 + A) ^ 4 * D3 ^ 2) := by
      have hstep := mul_le_mul harmD hhatT
        (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
        (mul_nonneg (hMa R hR) (mul_nonneg hpl20 hd0))
      refine hstep.trans ?_
      have hre : Ma R * (pl2 * D3 ^ 2) * (Bt R * A) ^ 2 =
          Ma R * (Bt R) ^ 2 * (A ^ 2 * (pl2 * D3 ^ 2)) := by ring
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (hMa R hR) (sq_nonneg _))
      rw [← hquart]
      exact mul_le_mul_of_nonneg_right hplA2
        (mul_nonneg hpl20 hd0)
    have hsum : Cq * ((fr * Bs R) ^ 2 * Mh R * ((1 + A) ^ 4 * D3 ^ 2) +
        Ma R * (Bt R) ^ 2 * ((1 + A) ^ 4 * D3 ^ 2)) =
        Cq * Kq R * ((1 + A) ^ 4 * D3 ^ 2) := by
      simp only [Kq]
      ring
    calc
      Cq * (_ + _) ≤ Cq * ((fr * Bs R) ^ 2 * Mh R * ((1 + A) ^ 4 * D3 ^ 2) +
          Ma R * (Bt R) ^ 2 * ((1 + A) ^ 4 * D3 ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) hCq
      _ = Cq * Kq R * ((1 + A) ^ 4 * D3 ^ 2) := hsum
  have hdecomp : deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
      deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s =
      (-(s / 2) : ℝ) • (riemannCurvatureCoefficientField (I := I) (M := M) g T -
          riemannCurvatureCoefficientField (I := I) (M := M) g U) +
        (-1 : ℝ) • (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
          connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU) := by
    rw [hgmT, hgmU, deTurckLieCovariantDerivativeRemainderTensor_eq (I := I) (M := M) g T hδT hδZ s,
      deTurckLieCovariantDerivativeRemainderTensor_eq (I := I) (M := M) g U hδU hδZ s]
    module
  have hs22 : (s / 2) ^ 2 ≤ 1 := LowRegularity.Solution.div_two_sq_le_one_of_nonneg_of_le_one hs.1 hs.2
  have hcf0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (riemannCurvatureCoefficientField (I := I) (M := M) g T -
        riemannCurvatureCoefficientField (I := I) (M := M) g U) := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) g _
  have hDenv : D3 ^ 2 ≤ (1 + A) ^ 4 * D3 ^ 2 := by
    calc D3 ^ 2 = 1 * D3 ^ 2 := (one_mul _).symm
      _ ≤ (1 + A) ^ 4 * D3 ^ 2 :=
        mul_le_mul_of_nonneg_right (one_le_one_add_pow_four hA) hd0
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
          deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s) =
      covariantJetNormSq (I := I) (M := M) g 2
        ((-(s / 2) : ℝ) • (riemannCurvatureCoefficientField (I := I) (M := M) g T -
            riemannCurvatureCoefficientField (I := I) (M := M) g U) +
          (-1 : ℝ) • (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
            connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU)) := by
      rw [hdecomp]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2
          ((-(s / 2) : ℝ) • (riemannCurvatureCoefficientField (I := I) (M := M) g T -
            riemannCurvatureCoefficientField (I := I) (M := M) g U)) +
        covariantJetNormSq (I := I) (M := M) g 2
          ((-1 : ℝ) • (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
            connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU))) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ = 2 * ((-(s / 2)) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (riemannCurvatureCoefficientField (I := I) (M := M) g T -
            riemannCurvatureCoefficientField (I := I) (M := M) g U) +
        (-1 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
            connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU)) := by
      rw [Analysis.Sobolev.covariantJetNormSq_smul, Analysis.Sobolev.covariantJetNormSq_smul]
    _ ≤ 2 * (Cc * D3 ^ 2 + Cq * Kq R * ((1 + A) ^ 4 * D3 ^ 2)) := by
      have h1 : (-(s / 2)) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (riemannCurvatureCoefficientField (I := I) (M := M) g T -
            riemannCurvatureCoefficientField (I := I) (M := M) g U) ≤ Cc * D3 ^ 2 := by
        have hle : (-(s / 2)) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (riemannCurvatureCoefficientField (I := I) (M := M) g T -
              riemannCurvatureCoefficientField (I := I) (M := M) g U) ≤
            1 * covariantJetNormSq (I := I) (M := M) g 2
              (riemannCurvatureCoefficientField (I := I) (M := M) g T -
                riemannCurvatureCoefficientField (I := I) (M := M) g U) := by
          have hss : (-(s / 2)) ^ 2 = (s / 2) ^ 2 := by ring
          rw [hss]
          exact mul_le_mul_of_nonneg_right hs22 hcf0
        rw [one_mul] at hle
        exact hle.trans hCFd
      have h2 : (-1 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
          (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
            connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU) ≤
          Cq * Kq R * ((1 + A) ^ 4 * D3 ^ 2) := by
        have hvv : ((-1 : ℝ) ^ 2 * covariantJetNormSq (I := I) (M := M) g 2
            (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
              connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU)) =
            covariantJetNormSq (I := I) (M := M) g 2
              (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmT -
                connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g gmU) := by ring
        rw [hvv]
        exact hQFd
      linarith
    _ ≤ C R * ((1 + A) ^ 4 * D3 ^ 2) := by
      have e1 : Cc * D3 ^ 2 ≤ Cc * ((1 + A) ^ 4 * D3 ^ 2) :=
        mul_le_mul_of_nonneg_left hDenv hCc
      have heq : C R * ((1 + A) ^ 4 * D3 ^ 2) =
          2 * (Cc * ((1 + A) ^ 4 * D3 ^ 2)) +
            2 * (Cq * Kq R * ((1 + A) ^ 4 * D3 ^ 2)) := by
        simp only [C]
        ring
      rw [heq]
      linarith

noncomputable def deTurckLieCovariantDerivativeRemainderPairTrace
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 6 :=
  Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
    (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
      (deTurckLieCovariantDerivativeRemainderTensor
        (I := I) (M := M) g T hδT hδZ s))

theorem exists_deTurckLieCovariantDerivativeRemainderPairTrace_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ D : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ D R) ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeRemainderPairTrace
            (I := I) (M := M) g T hδT hδZ s) ≤
        D R * (1 + A) ^ 4 := by
  obtain ⟨Dr, hDr, hr4⟩ := exists_deTurckLieCovariantDerivativeRemainderTensor_covariantJetNormSq_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun R => fr ^ 2 * Dr R, fun R hR => mul_nonneg (sq_nonneg _)
    (hDr R hR), ?_⟩
  intro T hT δ hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 s hs
  unfold deTurckLieCovariantDerivativeRemainderPairTrace
  have hIter : Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
      (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s) =
      OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) := rfl
  have hbase := hr4 T hT hδ_le hδ0 hδT hδZ R A hR hA hT2 hT3 hs
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) =
      covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) := by
      rw [hIter, covariantJetNormSq_rsDomDomCongrSection]
    _ ≤ fr * covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 5 _
    _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) :=
      mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 4 _) hfr
    _ ≤ fr * (fr * (Dr R * (1 + A) ^ 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbase hfr) hfr
    _ = fr ^ 2 * Dr R * (1 + A) ^ 4 := by ring

theorem exists_deTurckLieCovariantDerivativeRemainderPairTrace_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ C R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeRemainderPairTrace
              (I := I) (M := M) g T hδT hδZ s -
            deTurckLieCovariantDerivativeRemainderPairTrace
              (I := I) (M := M) g U hδU hδZ s) ≤
        C R * ((1 + A) ^ 4 * D3 ^ 2) := by
  obtain ⟨Cr, hCr, hr4p⟩ := exists_deTurckLieCovariantDerivativeRemainderTensor_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfrdef
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  refine ⟨fun R => fr ^ 2 * Cr R, fun R hR => mul_nonneg (sq_nonneg _)
    (hCr R hR), ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ R A D3 hR hA hD3
    hT2 hU2 hT3 hU3 hTU3 s hs
  unfold deTurckLieCovariantDerivativeRemainderPairTrace
  have hXsub :
      Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
        Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)) =
      Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
              deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) := by
    rw [← DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongr_sub, OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.Basic.Spectral.slotExtend_sub]
    rfl
  have hbase := hr4p T U hT hU hδ_le hδ0 hδT hδU hδZ R A D3 hR hA hD3
    hT2 hU2 hT3 hU3 hTU3 hs
  rw [hXsub, covariantJetNormSq_rsDomDomCongrSection]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
              deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) ≤
      fr * covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
            deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)) :=
      covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 5 _
    _ ≤ fr * (fr * covariantJetNormSq (I := I) (M := M) g 2
        (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s -
          deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)) :=
      mul_le_mul_of_nonneg_left (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 4 _) hfr
    _ ≤ fr * (fr * (Cr R * ((1 + A) ^ 4 * D3 ^ 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbase hfr) hfr
    _ = fr ^ 2 * Cr R * ((1 + A) ^ 4 * D3 ^ 2) := by ring

theorem exists_deTurckLieCovariantDerivativeRemainder_covariantJetNormSq_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, ∃ B0 B1 : ℝ → ℝ,
      0 < ρ ∧ (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ)
        (R A A4 D2 D3 D4 N : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ A4 → 0 ≤ D2 → 0 ≤ D3 → 0 ≤ D4 → 0 ≤ N →
        covariantJetNormSq (I := I) (M := M) g 2 T ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 U ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 T ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 U ≤ A4 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 4 (T - U) ≤ D4 ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖ ≤ N →
        ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
      covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδT hδZ
              Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s) -
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g U 0 hδU hδZ s) g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g U hδU hδZ
              Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s)) ≤
        (B0 R * (1 + A) * (D4 + D3 + D2 + N) +
          B1 R * A4 * (D3 + N)) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  obtain ⟨ρp, Cp, hρp, hCp, hlcvp⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLiePairTrace_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, Bp, hρb, hBp, hlcvb⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLiePairTrace_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Dx, hDx, hcovb⟩ := exists_deTurckLieCovariantDerivativeRemainderPairTrace_covariantJetNormSq_bound (I := I) (M := M) hDim g
  obtain ⟨Cx, hCx, hcovp⟩ := exists_deTurckLieCovariantDerivativeRemainderPairTrace_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Cip, hCip, hinterp⟩ := covariantJetNormSq_three_interpolation (I := I) (M := M) g 2
  let Bh : ℝ → ℝ := fun R => 2 * (Ca * Cp ^ 2 * Dx R + Ca * Bp ^ 2 * Cx R)
  let B0 : ℝ → ℝ := fun R => Real.sqrt (8 * Bh R)
  let B1 : ℝ → ℝ := fun R => Real.sqrt (8 * Bh R) * Cip * R
  have hBhnn : ∀ R : ℝ, 0 ≤ R → 0 ≤ Bh R := by
    intro R hR
    have h1 : (0 : ℝ) ≤ Ca * Cp ^ 2 * Dx R :=
      mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hDx R hR)
    have h2 : (0 : ℝ) ≤ Ca * Bp ^ 2 * Cx R :=
      mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hCx R hR)
    simp only [Bh]
    linarith
  refine ⟨min ρp ρb, B0, B1, lt_min hρp hρb,
    fun R hR => by
      simp only [B0]
      exact Real.sqrt_nonneg _,
    fun R hR => by
      simp only [B1]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hCip) hR, ?_⟩
  intro T U hT hU δ hδ_le hδ0 hδT hδU hδZ
    R A A4 D2 D3 D4 N hR hA hA4 hD2 hD3 hD4 hN
    hT2 hU2 hT3 hU3 hT4 hU4 hTU2 hTU3 hTU4 hTn hUn hTUn s hs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le (by norm_num)
  set gmT : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hδT hδZ s with hgmT
  set gmU : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g U 0 hδU hδZ s with hgmU
  set P : SmoothCcTensor g 0 2 := s • T with hcP
  set Q : SmoothCcTensor g 0 2 := s • U with hcQ
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hsabs : ‖s‖ ≤ (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hPtie : ∀ (x : M) (u v : TangentSpace I x),
      gmT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v := by
    intro x u v
    simpa only [hgmT, hcP, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
  have hQtie : ∀ (x : M) (u v : TangentSpace I x),
      gmU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g Q x u v := by
    intro x u v
    simpa only [hgmU, hcQ, convexPerturbation, smul_zero, zero_add] using
      metricPerturbationPath_inner_of_mem (I := I) g U 0 hδU hδZ hs_mem x u v
  have hPn : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρp := by
    rw [hcP, TensorHilbert.CovariantJet.ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTn.trans (min_le_left _ _))
  have hQn : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρp := by
    rw [hcQ, TensorHilbert.CovariantJet.ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn.trans (min_le_left _ _))
  have hQnb : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Q‖ ≤ ρb := by
    rw [hcQ, TensorHilbert.CovariantJet.ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hUn.trans (min_le_right _ _))
  have hPQn : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (P - Q)‖ ≤ N := by
    have hPQ : P - Q = s • (T - U) := by rw [hcP, hcQ, smul_sub]
    rw [hPQ, TensorHilbert.CovariantJet.ccTensorToHs_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_right hsabs (norm_nonneg _)).trans
      (by simpa using hTUn)
  set a : ℝ := Real.sqrt (Cip * (R * A4)) with hadef
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hasq : a ^ 2 = Cip * (R * A4) :=
    Real.sq_sqrt (mul_nonneg hCip (mul_nonneg hR hA4))
  have hT3i : covariantJetNormSq (I := I) (M := M) g 3 T ≤ a ^ 2 := by
    rw [hasq]
    exact hinterp T R A4 hR hA4 hT2 hT4
  have hU3i : covariantJetNormSq (I := I) (M := M) g 3 U ≤ a ^ 2 := by
    rw [hasq]
    exact hinterp U R A4 hR hA4 hU2 hU4
  set pl2 : ℝ := (1 + a) ^ 2 with hpl2
  have hpl21 : (1 : ℝ) ≤ pl2 := by
    rw [hpl2]
    nlinarith [ha0]
  have hpl20 : 0 ≤ pl2 := le_trans zero_le_one hpl21
  have hpl4 : (0 : ℝ) ≤ pl2 * pl2 := mul_nonneg hpl20 hpl20
  set u : ℝ := D3 ^ 2 + N ^ 2 with hu
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hD3le : D3 ^ 2 ≤ u := by
    rw [hu]
    linarith [sq_nonneg N]
  have hNu : N ^ 2 ≤ u := by
    rw [hu]
    linarith [sq_nonneg D3]
  have hUT :
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gmT g -
        deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M)
          g T hδT hδZ
            ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
              Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                Equiv.swap (0 : Fin 4) 1,
              Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
            ![(-1 : ℝ), -1, 1] s =
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) := by
    rw [hgmT]
    exact lieCov_residual (I := I) (M := M) g T hδ_lt hδT hδZ hT hs
  have hUU :
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gmU g -
        deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M)
          g U hδU hδZ
            ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
              Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                Equiv.swap (0 : Fin 4) 1,
              Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
            ![(-1 : ℝ), -1, 1] s =
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) := by
    rw [hgmU]
    exact lieCov_residual (I := I) (M := M) g U hδ_lt hδU hδZ hU hs
  rw [deTurckLieTopOrderPairingFamily_eq_deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M) g T hδT hδZ s,
    deTurckLieTopOrderPairingFamily_eq_deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M) g U hδU hδZ s, hUT, hUU]
  have htel :
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) -
        (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) =
      (-1 : ℝ) • (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
            cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
            Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)))) := by
    rw [OperatorField.operatorFieldComposition_sub_left, OperatorField.ccOperatorFieldComp_sub_right]
    module
  rw [htel, Analysis.Sobolev.covariantJetNormSq_smul, neg_one_sq, one_mul]
  have hPairD : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
        cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU) ≤ (Cp * N) ^ 2 := by
    refine (hlcvp P Q gmT gmU hPtie hQtie hPn hQn).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hPQn hCp) 2
  have hPairU : covariantJetNormSq (I := I) (M := M) g 2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU) ≤ Bp ^ 2 :=
    hlcvb Q gmU hQtie hQnb
  have hXT : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
        (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
          (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) ≤
      Dx R * (pl2 * pl2) := by
    refine (hcovb T hT hδ_le hδ0 hδT hδZ R a hR ha0 hT2 hT3i hs).trans
      (le_of_eq ?_)
    rw [hpl2]
    ring
  have hXD : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
        Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s))) ≤
      Cx R * ((pl2 * pl2) * D3 ^ 2) := by
    refine (hcovp T U hT hU hδ_le hδ0 hδT hδU hδZ R a D3 hR ha0 hD3
      hT2 hU2 hT3i hU3i hTU3 hs).trans (le_of_eq ?_)
    rw [hpl2]
    ring
  have hc1 : (0 : ℝ) ≤ Ca * Cp ^ 2 * Dx R :=
    mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hDx R hR)
  have hc2 : (0 : ℝ) ≤ Ca * Bp ^ 2 * Cx R :=
    mul_nonneg (mul_nonneg hCa (sq_nonneg _)) (hCx R hR)
  have hT1 : covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
          cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)))) ≤
      Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * u) := by
    refine (happ _ _).trans ?_
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hPairD hCa) hXT
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hCa (sq_nonneg _))
    refine hstep.trans ?_
    calc Ca * (Cp * N) ^ 2 * (Dx R * (pl2 * pl2)) =
        Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * N ^ 2) := by ring
      _ ≤ Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hNu hpl4) hc1
  have hT2b : covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
          Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)))) ≤
      Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * u) := by
    refine (happ _ _).trans ?_
    have hstep := mul_le_mul (mul_le_mul_of_nonneg_left hPairU hCa) hXD
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _)
      (mul_nonneg hCa (sq_nonneg _))
    refine hstep.trans ?_
    calc Ca * Bp ^ 2 * (Cx R * ((pl2 * pl2) * D3 ^ 2)) =
        Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * D3 ^ 2) := by ring
      _ ≤ Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * u) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hD3le hpl4) hc2
  have hwhole : covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmT -
            cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
            (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
              (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s))) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (cometricDoublePairTraceCoefficient (I := I) (M := M) g gmU)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g T hδT hδZ s)) -
            Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
                (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g U hδU hδZ s)))) ≤
      Bh R * ((pl2 * pl2) * u) := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (_ + _) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 _ +
            covariantJetNormSq (I := I) (M := M) g 2 _) :=
        Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * (Ca * Cp ^ 2 * Dx R * ((pl2 * pl2) * u) +
          Ca * Bp ^ 2 * Cx R * ((pl2 * pl2) * u)) := by
        linarith [hT1, hT2b]
      _ = Bh R * ((pl2 * pl2) * u) := by
        simp only [Bh]
        ring
  refine hwhole.trans ?_
  rw [hpl2, hu]
  simp only [B0, B1]
  exact quartic_product_sum_le_interpolation_square (hBhnn R hR) hCip hR hA hA4 hD2 hD3 hD4 hN hasq

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity

end
end

section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity

open DifferentialGeometry.Geometry.OperatorField.Defs.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition
open DifferentialGeometry.Analysis.Sobolev (deTurckLieConnectionDifferenceDerivCoeffField deTurckLieCovariantDerivativeInsertionField metricConnectionDifferenceLoweredCoefficient)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (iteratedCovGrad iteratedCovGrad_succ iteratedCovGrad_zero)
open DifferentialGeometry.Geometry.Operator.Tensor (rsDomDomCongrSection rsDomDomCongrSection_toSection)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (operatorFieldApply operatorFieldApplication_toSection operatorFieldApply slotExtend slotExtendFib_apply slotExtend_toSection)
open DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral (operatorFieldApplication_add_left operatorFieldApplication_add_right operatorFieldApplication_smul_left operatorFieldApplication_smul_right operatorFieldApplication_sub_left)
open DifferentialGeometry.Geometry.Connection.OperatorField (operatorFieldApply_assoc ccOperatorFieldComp operatorFieldComposition_slotExtend_apply operatorFieldComposition_toSection operatorFieldComposition_zero_eq_operatorFieldApply ccOperatorFieldComp)
open DifferentialGeometry.Analysis.Spectral (ccInputSlotSymm ccInputSlotSymm ccSlotSwapField ccSlotSwapField_toSection deTurckLieTopOrderPairingFamily lieCorrectionZeroMixedConnection lieCorrectionZeroRiemann lieCorrectionZeroVectorBundle lieCorrectionZeroField permCoeff ricciConnectionDifferenceQuadraticTerm ricciConnectionDifferenceQuadraticKernel rsDomDomCongr slotSwapFib slotSwapFib_apply Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self tail_base_split toModel_rsDomDomCongr_apply)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm (lieCorrectionZeroKappa)
open DifferentialGeometry.Analysis.Calculus.CovariantDerivative.OperatorApplication (slotExtendIter)

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion (slotInsertEndoCc)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus (slotInsertEndoCc_toSection)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference (koszulCovectorCoefficient_apply)
open DifferentialGeometry.Geometry.TensorField (slotInsertEndoFib_apply_eval)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne (ricciQuadraticPermutationCycleZeroOneThreeTwo ricciQuadraticPermutationCycleZeroOneTwo ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationSwapBlocks ricciQuadraticPermutationSwapZeroOne)
open DifferentialGeometry.Analysis.Spectral (ricciQuadraticPermutationCycleZeroThreeOneTwo ricciQuadraticPermutationCycleZeroThreeTwo ricciQuadraticPermutationSwapZeroTwo)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

namespace RicciDeTurckPairing

abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne :=
  DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne

abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne :=
  DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne

abbrev lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour :=
  DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour

end RicciDeTurckPairing

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

namespace RicciDeTurckPairing

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem ricciCovariantDerivativeConnectionDifference_self
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder (I := I) (M := M) g gm T) T =
      operatorFieldApply (I := I) (M := M) g 3 2
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm T)
        (iteratedCovGrad (I := I) g 0 2 1 T) := by
  rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  exact DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder_apply (I := I) (M := M) g gm T T

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotExtendIter_two_zero_two_apply (g : SmoothRiemannianMetric I M)
    (K : SmoothCcTensor g 0 2) (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
      (slotExtendIter (I := I) (M := M) g 0 2 2 K).toSection x) D =
    Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 2) x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from K.toSection x)
        (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) D := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  beta_reduce
  set kappa : Tensor0SSpace 2 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from K.toSection x)
      (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hkappa
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (slotExtendIter (I := I) (M := M) g 0 2 2 K).toSection x) D) m =
      Tensor0SSpace.toModel D ![m 0, m 1] *
        Tensor0SSpace.toModel kappa (fun j : Fin 2 => m (Fin.natAdd 2 j)) := by
    rw [show
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (slotExtendIter (I := I) (M := M) g 0 2 2 K).toSection x) D) =
          slotExtendFib (I := I) (M := M) 1 3 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
              (slotExtendIter (I := I) (M := M) g 0 2 1 K).toSection x) D
          from rfl]
    rw [show m = Fin.cons (m 0) (Fin.tail m) from (Fin.cons_self_tail m).symm]
    rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 1 3 x _ D
      (m 0) (Fin.tail m)]
    set D₁ : Tensor0SSpace 1 I x :=
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) with hD₁
    rw [show
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotExtendIter (I := I) (M := M) g 0 2 1 K).toSection x) D₁) =
          slotExtendFib (I := I) (M := M) 0 2 x
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
              K.toSection x) D₁ from rfl]
    rw [show (Fin.tail m : Fin 3 → E) =
        Fin.cons (m 1) (fun j : Fin 2 => m (Fin.natAdd 2 j)) from by
      funext k
      fin_cases k <;> rfl]
    rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 0 2 x _ D₁
      (m 1) (fun j : Fin 2 => m (Fin.natAdd 2 j))]
    rw [Analysis.Sobolev.tensor0SCurry_zero_apply (I := I) (M := M) x D₁ (m 1)]
    rw [ContinuousLinearMap.map_smul]
    rw [← hkappa, Tensor0SSpace.toModel_smul,
      smul_apply, smul_eq_mul]
    have hD₁val : Tensor0SSpace.toModel D₁ (fun _ : Fin 1 => m 1) =
        Tensor0SSpace.toModel D ![m 0, m 1] := by
      rw [hD₁, Multilinear.Bundle.tensor0S_curry_toModel_apply
        (I := I) (M := M) (n := 1) (T := D) (v0 := m 0)
        (vs := fun _ : Fin 1 => m 1)]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hD₁val]
    congr 1
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [hLHS, Tensor0SSpace.rightProductContinuousLinearMap_apply (I := I) x kappa D,
    Tensor0SSpace.toModel_ofModel,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  congr 1
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma slotExtendIter_three_zero_two_apply (g : SmoothRiemannianMetric I M)
    (K : SmoothCcTensor g 0 2) (x : M) (D : Tensor0SSpace 3 I x) :
    (show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 5 I x from
      (slotExtendIter (I := I) (M := M) g 0 2 3 K).toSection x) D =
    Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 2) x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from K.toSection x)
        (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) D := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  beta_reduce
  set kappa : Tensor0SSpace 2 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from K.toSection x)
      (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hkappa
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 5 I x from
        (slotExtendIter (I := I) (M := M) g 0 2 3 K).toSection x) D) m =
      Tensor0SSpace.toModel D ![m 0, m 1, m 2] *
        Tensor0SSpace.toModel kappa (fun j : Fin 2 => m (Fin.natAdd 3 j)) := by
    rw [show
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 5 I x from
          (slotExtendIter (I := I) (M := M) g 0 2 3 K).toSection x) D) =
          slotExtendFib (I := I) (M := M) 2 4 x
            (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
              (slotExtendIter (I := I) (M := M) g 0 2 2 K).toSection x) D
          from rfl]
    rw [show m = Fin.cons (m 0) (Fin.tail m) from (Fin.cons_self_tail m).symm]
    rw [DifferentialGeometry.Geometry.OperatorField.Basic.Connection.slotExtendFib_apply_eval (I := I) (M := M) 2 4 x _ D
      (m 0) (Fin.tail m)]
    set D₂ : Tensor0SSpace 2 I x :=
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) with hD₂
    rw [slotExtendIter_two_zero_two_apply (I := I) (M := M) g K x D₂, ← hkappa,
      Tensor0SSpace.rightProductContinuousLinearMap_apply (I := I) x kappa D₂,
      Tensor0SSpace.toModel_ofModel,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    have hD₂val : Tensor0SSpace.toModel D₂
        ((Fin.tail m : Fin 4 → E) ∘ Fin.castAdd 2) =
        Tensor0SSpace.toModel D ![m 0, m 1, m 2] := by
      rw [hD₂, Multilinear.Bundle.tensor0S_curry_toModel_apply
        (I := I) (M := M) (n := 2) (T := D) (v0 := m 0)
        (vs := (Fin.tail m : Fin 4 → E) ∘ Fin.castAdd 2)]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hD₂val]
    congr 2
    funext j
    fin_cases j <;> rfl
  rw [hLHS, Tensor0SSpace.rightProductContinuousLinearMap_apply (I := I) x kappa D,
    Tensor0SSpace.toModel_ofModel,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  congr 1
  congr 1
  funext k
  fin_cases k <;> rfl

noncomputable def metricConnectionDifferenceLoweringCoefficient
    (g : SmoothRiemannianMetric I M) : SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (permCoeff (I := I) (M := M) g (finRotate 3).symm)
    (Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.koszulOp (I := I) (M := M) g)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricConnectionDifferenceLoweringCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) =
      lieCorrectionZeroKappa (I := I) (M := M) g gm g := by
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, metricConnectionDifferenceLoweringCoefficient, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [show operatorFieldApply (I := I) (M := M) g 3 3
      (Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.koszulOp (I := I) (M := M) g)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 T) =
        DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g T by
      simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
        koszulCovectorCoefficient_apply (I := I) (M := M) g T hT]
  have hp : operatorFieldApply (I := I) (M := M) g 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3).symm)
      (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g T) =
        Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g T) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ccOperatorFieldComp_permCoeff_eq_domDomCongrSection (I := I) (M := M) g (finRotate 3).symm
        (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g T)
  rw [hp]
  exact (Analysis.Sobolev.kappa_self (I := I) (M := M) g gm T htie).symm

def tensorThreeTwoBlockPermutation : Equiv.Perm (Fin 5) :=
  ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩

noncomputable def tensorThreeTwoProductCoefficient
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 5 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 5 5
    (permCoeff (I := I) (M := M) g tensorThreeTwoBlockPermutation)
    (slotExtendIter (I := I) (M := M) g 0 2 3 W)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem tensorThreeTwoProductCoefficient_apply
    (g : SmoothRiemannianMetric I M) (K : SmoothCcTensor g 0 3)
    (W : SmoothCcTensor g 0 2) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 5
        (tensorThreeTwoProductCoefficient (I := I) (M := M) g W) K =
      ccOperatorFieldComp (I := I) (M := M) g 0 2 5
        (slotExtendIter (I := I) (M := M) g 0 3 2 K) W := by
  have hp (ρ : Equiv.Perm (Fin 5)) (S : SmoothCcTensor g 0 5) :
      ccOperatorFieldComp (I := I) (M := M) g 0 5 5
          (permCoeff (I := I) (M := M) g ρ) S =
        Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g ρ S := by
    simpa only [ccOperatorFieldComp] using Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ccOperatorFieldComp_permCoeff_eq_domDomCongrSection (I := I) (M := M) g ρ S
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldComposition_zero_eq_operatorFieldApply, tensorThreeTwoProductCoefficient,
    ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← operatorFieldComposition_zero_eq_operatorFieldApply, hp]
  apply Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  rw [Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rw [Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [slotExtendIter_three_zero_two_apply (I := I) (M := M) g W x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        K.toSection x) (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)),
    Analysis.Sobolev.slotExtendIter_rank_two_by_rank_three_apply (I := I) (M := M) g K x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        W.toSection x) (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))]
  rw [Tensor0SSpace.rightProductContinuousLinearMap_apply, Tensor0SSpace.rightProductContinuousLinearMap_apply,
    Tensor0SSpace.toModel_ofModel, Tensor0SSpace.toModel_ofModel,
    Bundle.continuousMultilinearMap.modelProduct_apply,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  have hK :
      ((fun i => m (tensorThreeTwoBlockPermutation i)) ∘ Fin.castAdd 2) =
        (fun j : Fin 3 => m (Fin.natAdd 2 j)) := by
    funext j
    fin_cases j <;> rfl
  have hW :
      ((fun i => m (tensorThreeTwoBlockPermutation i)) ∘ Fin.natAdd 3) =
        (![m 0, m 1] : Fin 2 → E) := by
    funext j
    fin_cases j <;> rfl
  have hK₀ :
      (m ∘ Fin.natAdd 2) =
        (fun j : Fin 3 => m (Fin.natAdd 2 j)) := rfl
  have hW₀ :
      (m ∘ Fin.castAdd 3) = (![m 0, m 1] : Fin 2 → E) := by
    funext j
    fin_cases j <;> rfl
  rw [hK, hW, hK₀, hW₀]
  exact mul_comm _ _

noncomputable def lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient
    (g gm gB : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (σlast : Equiv.Perm (Fin 4)) : SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (Analysis.Sobolev.reindexedPureTrace (I := I) (M := M) g gm 2 σlast)
    (ccOperatorFieldComp (I := I) (M := M) g 3 6 4
      (Analysis.Sobolev.reindexedPureTrace (I := I) (M := M) g gm 4
        RicciDeTurckPairing.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne)
      (ccOperatorFieldComp (I := I) (M := M) g 3 3 6
        (slotExtendIter (I := I) (M := M) g 0 3 3
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm gB))
        (ccOperatorFieldComp (I := I) (M := M) g 3 5 3
          (Analysis.Sobolev.reindexedPureTrace (I := I) (M := M) g gm 3
            RicciDeTurckPairing.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour)
          (ccOperatorFieldComp (I := I) (M := M) g 3 3 5
            (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
            (metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)))))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_apply
    (g gm gB : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (σlast : Equiv.Perm (Fin 4))
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (Analysis.Sobolev.lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm gB σlast) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W σlast)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  have hprod :
      operatorFieldApply (I := I) (M := M) g 2 5
          (slotExtendIter (I := I) (M := M) g 0 3 2
            (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g)) W =
        operatorFieldApply (I := I) (M := M) g 3 5
          (tensorThreeTwoProductCoefficient (I := I) (M := M) g W)
          (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      (tensorThreeTwoProductCoefficient_apply (I := I) (M := M) g
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g) W).symm
  have hconn :
      operatorFieldApply (I := I) (M := M) g 3 3
          (metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) =
        metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g gm g := by
    change operatorFieldApply (I := I) (M := M) g 3 3
        (metricConnectionDifferenceLoweringCoefficient (I := I) (M := M) g)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) =
      lieCorrectionZeroKappa (I := I) (M := M) g gm g
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      metricConnectionDifferenceLoweringCoefficient_apply (I := I) (M := M) g gm P hP htie
  rw [Analysis.Sobolev.lieCorrectionZeroMixedConnectionHalfExpansion]
  conv_lhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [hprod, ← hconn]
  rw [lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient]
  conv_rhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc,
      ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]

noncomputable def lieCorrectionZeroMixedConnectionDerivativeCoefficient
    (g gm gB : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  (2 : ℝ) •
    (lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W
        RicciDeTurckPairing.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
      lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient (I := I) (M := M) g gm gB W
        (Analysis.Sobolev.lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * RicciDeTurckPairing.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionDerivativeCoefficient_apply
    (g gm gB : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (Analysis.Sobolev.lieCorrectionZeroMixedConnectionExpansion (I := I) (M := M) g gm gB) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionZeroMixedConnectionDerivativeCoefficient (I := I) (M := M) g gm gB W)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [Analysis.Sobolev.lieCorrectionZeroMixedConnectionExpansion, operatorFieldApplication_smul_left, operatorFieldApplication_add_left]
  have hhalf := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_apply (I := I) (M := M) g gm gB P W
    RicciDeTurckPairing.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne hP htie
  have hhalf' := lieCorrectionZeroMixedConnectionHalfDerivativeCoefficient_apply (I := I) (M := M) g gm gB P W
    (Analysis.Sobolev.lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * RicciDeTurckPairing.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) hP htie
  rw [hhalf, hhalf']
  rw [lieCorrectionZeroMixedConnectionDerivativeCoefficient, operatorFieldApplication_smul_left, operatorFieldApplication_add_left]

noncomputable def lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (LieCorrection.ZeroOrder.Coefficient.reindexedCometricDoubleTrace (I := I) (M := M) g gm)
    (ccOperatorFieldComp (I := I) (M := M) g 3 1 4
      (LieCorrection.ZeroOrder.Coefficient.lieCorrectionZeroVectorBundleMetricConnectionDifferenceTerm (I := I) (M := M) g gm)
      (ccOperatorFieldComp (I := I) (M := M) g 3 1 1
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0 W)
        (ccOperatorFieldComp (I := I) (M := M) g 3 3 1
          (Analysis.Sobolev.reindexedPureTrace (I := I) (M := M) g gm 1 (Equiv.refl _))
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm))))

noncomputable def lieCorrectionZeroVectorBundleDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  (2 : ℝ) • lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient (I := I) (M := M) g gm W

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem lieCorrectionZeroVectorBundleDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (LieCorrection.ZeroOrder.VectorBundle.lieCorrectionZeroVectorBundleExpansion (I := I) (M := M) g gm) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (lieCorrectionZeroVectorBundleDerivativeCoefficient (I := I) (M := M) g gm W)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  have hip := OperatorField.operatorFieldApplication_ipLowCc_eq_cometricRaiseSlot0Field (I := I) (M := M) g (DeTurckVectorField.deTurckVectorFieldCovector (I := I) (M := M) g gm g) W
  have hw := LieCorrection.ZeroOrder.VectorBundle.deTurckVectorFieldCovector_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gm
  have hconn := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g gm P hP htie
  rw [LieCorrection.ZeroOrder.VectorBundle.lieCorrectionZeroVectorBundleExpansion, operatorFieldApplication_smul_left]
  rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [hip]
  rw [hw, operatorFieldComposition_zero_eq_operatorFieldApply]
  rw [← hconn]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply]
  rw [lieCorrectionZeroVectorBundleDerivativeCoefficient, lieCorrectionZeroVectorBundleUnscaledDerivativeCoefficient, operatorFieldApplication_smul_left]
  conv_rhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]

noncomputable def connectionDifferenceInsertionInnerDerivativeCoefficient
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (slotInsertEndoCc (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g W))
    (permCoeff (I := I) (M := M) g (finRotate 3))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_ccTensorBilin_toModel
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 2)
    (x : M) (v : Fin 2 → E) :
    Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 S x v =
      ccTensorBilin (I := I) g S x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) := by
  have h := Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g S x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
  change Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 S x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))] = _ at h
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma connContr11_insert_toModel
    (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 3 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x) D) v =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 2))),
          v 0] := by
  rw [RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField_toSection, Analysis.Parabolic.RicciLinearization.ConnectionDifference.connectionContraction_one_one_insert]
  congr 1

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem connectionDifferenceInsertionInnerDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 3
        (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 3
        (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
        (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm) := by
  rw [connectionDifferenceInsertionInnerDerivativeCoefficient, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [show operatorFieldApply (I := I) (M := M) g 3 3
      (permCoeff (I := I) (M := M) g (finRotate 3))
      (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm) =
        Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
          (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm) by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ccOperatorFieldComp_permCoeff_eq_domDomCongrSection (I := I) (M := M) g (finRotate 3)
        (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm)]
  apply Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  apply ContinuousMultilinearMap.ext
  intro m
  rw [Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [connContr11_insert_toModel]
  change Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x _ = _
  rw [unitModel_eq_ccTensorBilin_toModel]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm]
  change _ = Tensor0SSpace.toModel
    (DifferentialGeometry.Geometry.TensorField.SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 3 0 x
      (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g W x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
          (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm)).toSection x)
        (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) m
  rw [slotInsertEndoFib_apply_eval]
  change _ = Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 3
    (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3)
      (Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gm)) x
    (Function.update m 0
      (tangentLinearMapToModel (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g W x) (m 0)))
  rw [Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i =>
      Function.update m 0
        (tangentLinearMapToModel (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g W x) (m 0))
          ((finRotate 3) i)) =
        ![m 1, m 2,
          tangentLinearMapToModel (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g W x) (m 0)] by
    funext j
    fin_cases j <;> rfl]
  have hlow := Analysis.Parabolic.DeTurckRicci.VectorField.connectionDifferenceLoweredCc_unitModel_apply (I := I) (M := M) g gm x
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      (![m 1, m 2, tangentLinearMapToModel (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g W x) (m 0)] i))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hlow
  rw [hlow]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, tangentLinearMapToModel_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [g.symm, DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo_apply, DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.inner_symmRaiseEndo]
  exact ccTensorBilinSymm_symm (I := I) g W x _ _

noncomputable def connectionDifferenceInsertionInnerActionCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 3 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 3 3
    (connectionDifferenceInsertionInnerDerivativeCoefficient (I := I) (M := M) g W)
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g gm)

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem connectionDifferenceInsertionInnerActionCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 3
        (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 3
        (connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm W)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [connectionDifferenceInsertionInnerDerivativeCoefficient_apply (I := I) (M := M) g gm W]
  rw [← DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator_apply (I := I) (M := M) g gm P hP htie]
  rw [connectionDifferenceInsertionInnerActionCoefficient, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem operatorFieldApplication_reindexCoefficientInputSlots_symmetrized_input
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (R : SmoothCcTensor g 2 s) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 s
        (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 s R RicciDeTurck.ConnectionDifference.OrderZero.innerContractionInputSwap)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 2 s R
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) := by
  have hperm : RicciDeTurck.ConnectionDifference.OrderZero.innerContractionInputSwap = Equiv.swap (0 : Fin 2) 1 := by
    ext j
    fin_cases j <;> rfl
  rw [hperm]
  apply Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  rw [Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots_toSection, DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlotsFiber_apply]
  have hu : Tensor0SSpace.ofModel
      (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W).toSection x)
            (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)))) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W).toSection x)
        (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) := by
    apply Tensor0SSpace.toModel_injective
    change ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
            (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W).toSection x)
            (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W).toSection x)
          (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
    apply ContinuousMultilinearMap.ext
    intro v
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hv : (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] := by
      funext j
      fin_cases j <;> rfl
    have hv' : v = ![v 0, v 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hv]
    conv_rhs => rw [hv']
    change Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x ![v 1, v 0] =
      Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x ![v 0, v 1]
    have hleft := Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g
      (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
    have hright := Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g
      (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
    change Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))] = _ at hleft
    change Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))] = _ at hright
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hleft hright
    rw [hleft, hright, Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm, Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm]
    exact ccTensorBilinSymm_symm (I := I) g W x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
  rw [hu]

private noncomputable def nestedConnectionDifferenceKernelTerm_swapZeroOne_cycleZeroThreeOneTwo
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g ricciQuadraticPermutationCycleZeroThreeOneTwo)
    (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 3
        (permCoeff (I := I) (M := M) g ricciQuadraticPermutationSwapZeroOne)
        (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm)))

noncomputable def ricciQuadraticKernelDerivativeNestedTerm
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (mid : Equiv.Perm (Fin 3)) (out : Equiv.Perm (Fin 4)) :
    SmoothCcTensor g 3 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g out)
    (ccOperatorFieldComp (I := I) (M := M) g 3 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (ccOperatorFieldComp (I := I) (M := M) g 3 3 3
        (permCoeff (I := I) (M := M) g mid)
        (connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm W)))

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem ricciQuadraticKernelDerivativeNestedTerm_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (mid : Equiv.Perm (Fin 3)) (out : Equiv.Perm (Fin 4))
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
          (permCoeff (I := I) (M := M) g out)
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
            (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
            (ccOperatorFieldComp (I := I) (M := M) g 2 3 3
              (permCoeff (I := I) (M := M) g mid)
              (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm))))
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W mid out)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  have hinner := connectionDifferenceInsertionInnerActionCoefficient_apply (I := I) (M := M) g gm P W hP htie
  conv_lhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [hinner]
  rw [ricciQuadraticKernelDerivativeNestedTerm]
  conv_rhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem nestedConnectionDifferenceKernelTerm_swapZeroOne_cycleZeroThreeOneTwo_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4 (nestedConnectionDifferenceKernelTerm_swapZeroOne_cycleZeroThreeOneTwo (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationSwapZeroOne ricciQuadraticPermutationCycleZeroThreeOneTwo)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [nestedConnectionDifferenceKernelTerm_swapZeroOne_cycleZeroThreeOneTwo]
  exact ricciQuadraticKernelDerivativeNestedTerm_apply (I := I) (M := M) g gm P W
    ricciQuadraticPermutationSwapZeroOne ricciQuadraticPermutationCycleZeroThreeOneTwo hP htie

private noncomputable def reindexedNestedConnectionDifferenceKernelTerm_swapZeroOne_swapBlocks
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g ricciQuadraticPermutationSwapBlocks)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
        (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
        (ccOperatorFieldComp (I := I) (M := M) g 2 3 3
          (permCoeff (I := I) (M := M) g ricciQuadraticPermutationSwapZeroOne)
          (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm))))
    RicciDeTurck.ConnectionDifference.OrderZero.innerContractionInputSwap

private noncomputable def nestedConnectionDifferenceKernelTerm_rotateInputs_cycleZeroThreeTwo
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g ricciQuadraticPermutationCycleZeroThreeTwo)
    (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 3
        (permCoeff (I := I) (M := M) g ricciQuadraticPermutationRotateInputs)
        (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm)))

private noncomputable def reindexedDirectConnectionDifferenceKernelTerm_cycleZeroOneThreeTwo
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g ricciQuadraticPermutationCycleZeroOneThreeTwo)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
        (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
        (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm)))
    RicciDeTurck.ConnectionDifference.OrderZero.innerContractionInputSwap

private noncomputable def directConnectionDifferenceKernelTerm_cycleZeroOneTwo
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g ricciQuadraticPermutationCycleZeroOneTwo)
    (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm))

private noncomputable def reindexedNestedConnectionDifferenceKernelTerm_rotateInputs_swapZeroTwo
    (g gm : SmoothRiemannianMetric I M) : SmoothCcTensor g 2 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g ricciQuadraticPermutationSwapZeroTwo)
      (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
        (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
        (ccOperatorFieldComp (I := I) (M := M) g 2 3 3
          (permCoeff (I := I) (M := M) g ricciQuadraticPermutationRotateInputs)
          (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm))))
    RicciDeTurck.ConnectionDifference.OrderZero.innerContractionInputSwap

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private noncomputable def ricciConnectionDifferenceQuadraticKernelSum
    (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
      nestedConnectionDifferenceKernelTerm_swapZeroOne_cycleZeroThreeOneTwo (I := I) (M := M) g gm +
      reindexedNestedConnectionDifferenceKernelTerm_swapZeroOne_swapBlocks (I := I) (M := M) g gm +
      nestedConnectionDifferenceKernelTerm_rotateInputs_cycleZeroThreeTwo (I := I) (M := M) g gm +
      reindexedDirectConnectionDifferenceKernelTerm_cycleZeroOneThreeTwo (I := I) (M := M) g gm +
      directConnectionDifferenceKernelTerm_cycleZeroOneTwo (I := I) (M := M) g gm +
      reindexedNestedConnectionDifferenceKernelTerm_rotateInputs_swapZeroTwo (I := I) (M := M) g gm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem ricciConnectionDifferenceQuadraticKernel_eq_sum
    (g gm : SmoothRiemannianMetric I M) :
    ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm =
      ricciConnectionDifferenceQuadraticKernelSum (I := I) (M := M) g gm := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  unfold ricciConnectionDifferenceQuadraticKernel ricciConnectionDifferenceQuadraticKernelSum
  rfl

noncomputable def ricciQuadraticKernelDerivativeDirectTerm
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (out : Equiv.Perm (Fin 4)) : SmoothCcTensor g 3 4 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 4
      (permCoeff (I := I) (M := M) g out)
    (ccOperatorFieldComp (I := I) (M := M) g 3 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (connectionDifferenceInsertionInnerActionCoefficient (I := I) (M := M) g gm W))

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem ricciQuadraticKernelDerivativeDirectTerm_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (out : Equiv.Perm (Fin 4))
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4
        (ccOperatorFieldComp (I := I) (M := M) g 2 4 4
          (permCoeff (I := I) (M := M) g out)
          (ccOperatorFieldComp (I := I) (M := M) g 2 3 4
            (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
            (RicciDeTurck.ConnectionDifference.OrderZero.connectionDifferenceContrInsertionInnerField (I := I) g gm)))
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W out)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  have hinner := connectionDifferenceInsertionInnerActionCoefficient_apply (I := I) (M := M) g gm P W hP htie
  conv_lhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]
  rw [hinner]
  rw [ricciQuadraticKernelDerivativeDirectTerm]
  conv_rhs =>
    rw [← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem reindexedNestedConnectionDifferenceKernelTerm_swapZeroOne_swapBlocks_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4 (reindexedNestedConnectionDifferenceKernelTerm_swapZeroOne_swapBlocks (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationSwapZeroOne ricciQuadraticPermutationSwapBlocks)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [reindexedNestedConnectionDifferenceKernelTerm_swapZeroOne_swapBlocks, operatorFieldApplication_reindexCoefficientInputSlots_symmetrized_input]
  exact ricciQuadraticKernelDerivativeNestedTerm_apply (I := I) (M := M) g gm P W
    ricciQuadraticPermutationSwapZeroOne ricciQuadraticPermutationSwapBlocks hP htie

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem nestedConnectionDifferenceKernelTerm_rotateInputs_cycleZeroThreeTwo_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4 (nestedConnectionDifferenceKernelTerm_rotateInputs_cycleZeroThreeTwo (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationCycleZeroThreeTwo)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [nestedConnectionDifferenceKernelTerm_rotateInputs_cycleZeroThreeTwo]
  exact ricciQuadraticKernelDerivativeNestedTerm_apply (I := I) (M := M) g gm P W
    ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationCycleZeroThreeTwo hP htie

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem reindexedDirectConnectionDifferenceKernelTerm_cycleZeroOneThreeTwo_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4 (reindexedDirectConnectionDifferenceKernelTerm_cycleZeroOneThreeTwo (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W ricciQuadraticPermutationCycleZeroOneThreeTwo)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [reindexedDirectConnectionDifferenceKernelTerm_cycleZeroOneThreeTwo, operatorFieldApplication_reindexCoefficientInputSlots_symmetrized_input]
  exact ricciQuadraticKernelDerivativeDirectTerm_apply (I := I) (M := M) g gm P W ricciQuadraticPermutationCycleZeroOneThreeTwo hP htie

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem directConnectionDifferenceKernelTerm_cycleZeroOneTwo_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4 (directConnectionDifferenceKernelTerm_cycleZeroOneTwo (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W ricciQuadraticPermutationCycleZeroOneTwo)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [directConnectionDifferenceKernelTerm_cycleZeroOneTwo]
  exact ricciQuadraticKernelDerivativeDirectTerm_apply (I := I) (M := M) g gm P W ricciQuadraticPermutationCycleZeroOneTwo hP htie

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem reindexedNestedConnectionDifferenceKernelTerm_rotateInputs_swapZeroTwo_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 4 (reindexedNestedConnectionDifferenceKernelTerm_rotateInputs_swapZeroTwo (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 4
        (ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationSwapZeroTwo)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [reindexedNestedConnectionDifferenceKernelTerm_rotateInputs_swapZeroTwo, operatorFieldApplication_reindexCoefficientInputSlots_symmetrized_input]
  exact ricciQuadraticKernelDerivativeNestedTerm_apply (I := I) (M := M) g gm P W
    ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationSwapZeroTwo hP htie

noncomputable def ricciQuadraticKernelDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 4 :=
  ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationSwapZeroOne ricciQuadraticPermutationCycleZeroThreeOneTwo +
    ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationSwapZeroOne ricciQuadraticPermutationSwapBlocks +
    ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationCycleZeroThreeTwo +
    ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W ricciQuadraticPermutationCycleZeroOneThreeTwo +
    ricciQuadraticKernelDerivativeDirectTerm (I := I) (M := M) g gm W ricciQuadraticPermutationCycleZeroOneTwo +
    ricciQuadraticKernelDerivativeNestedTerm (I := I) (M := M) g gm W ricciQuadraticPermutationRotateInputs ricciQuadraticPermutationSwapZeroTwo

noncomputable def ricciConnectionDifferenceQuadraticDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ccOperatorFieldComp (I := I) (M := M) g 3 4 2
    (RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gm)
    (ricciQuadraticKernelDerivativeCoefficient (I := I) (M := M) g gm W)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem ricciConnectionDifferenceQuadraticDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gm)
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W) =
      operatorFieldApply (I := I) (M := M) g 3 2
        (ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  rw [ricciConnectionDifferenceQuadraticTerm, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ricciConnectionDifferenceQuadraticKernel_eq_sum]
  unfold ricciConnectionDifferenceQuadraticKernelSum
  simp only [operatorFieldApplication_add_left]
  have h0 := nestedConnectionDifferenceKernelTerm_swapZeroOne_cycleZeroThreeOneTwo_apply (I := I) (M := M) g gm P W hP htie
  have h1 := reindexedNestedConnectionDifferenceKernelTerm_swapZeroOne_swapBlocks_apply (I := I) (M := M) g gm P W hP htie
  have h2 := nestedConnectionDifferenceKernelTerm_rotateInputs_cycleZeroThreeTwo_apply (I := I) (M := M) g gm P W hP htie
  have h3 := reindexedDirectConnectionDifferenceKernelTerm_cycleZeroOneThreeTwo_apply (I := I) (M := M) g gm P W hP htie
  have h4 := directConnectionDifferenceKernelTerm_cycleZeroOneTwo_apply (I := I) (M := M) g gm P W hP htie
  have h5 := reindexedNestedConnectionDifferenceKernelTerm_rotateInputs_swapZeroTwo_apply (I := I) (M := M) g gm P W hP htie
  rw [h0, h1, h2, h3, h4, h5]
  rw [ricciConnectionDifferenceQuadraticDerivativeCoefficient, ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldApply_assoc, ricciQuadraticKernelDerivativeCoefficient]
  simp only [operatorFieldApplication_add_left]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem operatorFieldApplication_ccSlotSwapField_apply
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ccSlotSwapField (I := I) (M := M) g) W =
      Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) W := by
  apply Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  rw [Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    ccSlotSwapField_toSection]
  change Tensor0SSpace.toModel
      (slotSwapFib (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x) (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) v =
    (ContinuousMultilinearMap.domDomCongr
      (Equiv.swap (0 : Fin 2) 1)
      (Analysis.Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 W x)) v
  rw [slotSwapFib_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

noncomputable def ricciConnectionDifferenceDerivativeCoefficient
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 3 2 :=
  ricciConnectionDifferenceQuadraticDerivativeCoefficient (I := I) (M := M) g gm W +
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDerivativeTransposedCoefficient (I := I) (M := M) g gm
      (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W)

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem ricciConnectionDifferenceDerivativeCoefficient_apply
    (g gm : SmoothRiemannianMetric I M) (P W : SmoothCcTensor g 0 2)
    (hP : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g P x u v =
        ccTensorBilin (I := I) g P x v u)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W =
      operatorFieldApply (I := I) (M := M) g 3 2
        (ricciConnectionDifferenceDerivativeCoefficient (I := I) (M := M) g gm W)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 2 P) := by
  have hsymmInput := DifferentialGeometry.Analysis.Spectral.operatorFieldApply_ccInputSlotSymm (I := I) (M := M) g
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm P) W
  have haa := ricciConnectionDifferenceQuadraticDerivativeCoefficient_apply (I := I) (M := M) g gm P W hP htie
  have hda := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciCovariantDerivativeConnectionDifferenceLowOrder_apply (I := I) (M := M) g gm P
    (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W)
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient, hsymmInput,
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceLowOrderCoefficient, operatorFieldApplication_add_left]
  rw [haa, hda]
  rw [ricciConnectionDifferenceDerivativeCoefficient, operatorFieldApplication_add_left]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem lowerScalePathIntegrand_decomposition
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M) g g T hδ hδZ s =
      let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
      ((((-2 : ℝ) •
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g -
            deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
              Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s)) +
        lieCorrectionZeroVectorBundle (I := I) (M := M) g gm) +
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g) +
        lieCorrectionZeroRiemann (I := I) (M := M) g gm := by
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.selfLow_good (I := I) (M := M)
    g g T hT hδ_lt hδ hδZ hs]
  let gm := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  let Q := deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
    Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
  have hlie :
      Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gm g +
          lieCorrectionZeroField (I := I) (M := M) g gm g - Q =
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g - Q) +
          lieCorrectionZeroVectorBundle (I := I) (M := M) g gm +
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g +
          lieCorrectionZeroRiemann (I := I) (M := M) g gm := by
    calc
      _ = (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gm g - Q) +
          (lieCorrectionZeroField (I := I) (M := M) g gm g +
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) := by
        rw [deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm]
        abel
      _ = _ := by
        rw [tail_base_split (I := I) (M := M) g gm g]
        simp only [sub_self, zero_add]
        abel
  calc
    _ = (-2 : ℝ) •
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.symmetrizedRicciConnectionDifferenceLowOrderCoefficient (I := I) (M := M) g gm (s • T) +
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gm g +
          lieCorrectionZeroField (I := I) (M := M) g gm g - Q) := by
      simp only [gm, Q]
      abel
    _ = _ := by
      rw [hlie]
      simp only [gm, Q]
      abel

end RicciDeTurckPairing
end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity
end
end
