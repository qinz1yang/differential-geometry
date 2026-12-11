module
public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.SecondOrderCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.LowOrderKappaBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.Decomposition
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.RadiusFreeJetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.ReindexingNorm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.InteriorProductJetBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Jets
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Basic

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.CovariantDerivativeBackgroundDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.SymmetrizedSlotInsertion
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.ReverseMetricSlot
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.ReindexedPureTraceCovariantJet
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.BackgroundDifference.FirstOrder
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.VectorBundle.Expansion

@[expose] public section

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricRaiseSlot0Field_add_at_zero
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0 (W + W') =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0 W +
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_add,
    Tensor.cometricRaiseSlot0Field_toSection]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem deTurckVectorFieldCovector_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gU g) =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 1
        (reindexedPureTrace (I := I) (M := M) g gT 1 (Equiv.refl _) -
          reindexedPureTrace (I := I) (M := M) g gU 1 (Equiv.refl _))
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
  rw [LieCorrection.ZeroOrder.VectorBundle.deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gT g_bg g,
    LieCorrection.ZeroOrder.VectorBundle.deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gU g_bg g]
  rw [OperatorField.operatorFieldComposition_sub_left]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g) =
      Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 1
          ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
            (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gU g))) := by
  rw [DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq (I := I) (M := M) g g_bg gT,
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq (I := I) (M := M) g g_bg gU,
    ← domDomCongrSection_sub, ← covGrad_sub]

omit [I.Boundaryless] in
theorem metricComparisonEndomorphism_third_slot_difference_covariantJetNormSq_two_le
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u)
    (hU : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g U x u v =
        ccTensorBilin (I := I) g U x v u)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
          Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  have hsymm : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    have hTs := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g T hT
    have hUs := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g U hU
    change Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T = T at hTs
    change Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g U = U at hUs
    change Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g (T - U) = T - U
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub, hTs, hUs]
  rw [← EndomorphismInsertion.slotInsertEndoCc_sub,
    DifferentialGeometry.Analysis.Spectral.reverseMetricSlot_sub (I := I) (M := M)
      g gT gU T U hTtie hUtie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
          (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
            (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))) :=
      covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g 3 2
        (SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g (T - U))
    _ = (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      rw [SymmetricEndomorphism.insert_symmRaise_eq, covariantJetNormSq_cometricRaiseSlot0Field,
        covariantJetNormSq_domDomCongrSection, hsymm]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCoefficient_backgroundDifference_decomposition
    (g gT gU gB : SmoothRiemannianMetric I M) :
    ((Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gT gB +
          lieCorrectionZeroField (I := I) (M := M) g gT gB) -
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gT g +
          lieCorrectionZeroField (I := I) (M := M) g gT g)) -
      ((Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gU gB +
          lieCorrectionZeroField (I := I) (M := M) g gU gB) -
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gU g +
          lieCorrectionZeroField (I := I) (M := M) g gU g)) =
      (((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
            deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
            deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) +
        (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
            (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
          ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
            (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
              lieCorrectionZeroInsertion (I := I) (M := M) g gU g)))) +
      ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) := by
  rw [← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gT gB,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gT g,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gU gB,
    ← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField
      (I := I) (M := M) g gU g,
    lieCorrectionZero_decomp (I := I) (M := M) g gT gB,
    lieCorrectionZero_decomp (I := I) (M := M) g gT g,
    lieCorrectionZero_decomp (I := I) (M := M) g gU gB,
    lieCorrectionZero_decomp (I := I) (M := M) g gU g]
  module

omit [BoundarylessManifold I M] in
private theorem exists_operatorFieldComposition_covariantJetNormSq_one_le_one_two
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        covariantJetNormSq (I := I) (M := M) g 1
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * covariantJetNormSq (I := I) (M := M) g 1 Φ *
            covariantJetNormSq (I := I) (M := M) g 2 W := by
  obtain ⟨C₀, hC₀, happ⟩ :=
    exists_sobolev_norm_comp_le_of_h1_h2 (I := I) (M := M) hDim g p r c
  refine ⟨C₀ ^ 2, sq_nonneg _, ?_⟩
  intro Φ W
  let A : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 1 Φ)
  let B : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 W)
  have hΦ0 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g Φ
  have hW0 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = covariantJetNormSq (I := I) (M := M) g 1 Φ := by
    simpa only [A] using Real.sq_sqrt hΦ0
  have hBsq : B ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 W := by
    simpa only [B] using Real.sq_sqrt hW0
  have hnorm := happ Φ W A B hA hB
    (by simpa only [covariantJetNormSq, Nat.reduceAdd] using le_of_eq hAsq.symm)
    (by simpa only [covariantJetNormSq, Nat.reduceAdd] using le_of_eq hBsq.symm)
  have hsq := pow_le_pow_left₀
    (norm_nonneg (⟨OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
      Tensor.Variational.SmoothCcTensorH1 g p c)) hnorm 2
  rw [h1_norm_sq_jet (I := I) (M := M) g p c
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)] at hsq
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      (C₀ * A * B) ^ 2 := by
        simpa only [covariantJetNormSq, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add, Nat.add_zero, Nat.reduceAdd,
          CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ] using hsq
    _ = C₀ ^ 2 * covariantJetNormSq (I := I) (M := M) g 1 Φ *
        covariantJetNormSq (I := I) (M := M) g 2 W := by
      rw [mul_pow, mul_pow, hAsq, hBsq]

omit [I.Boundaryless] in
private theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_difference_covariantJetNormSq_one_le
    (g gT gU : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 1
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g) := by
  let fr : ℝ := Module.finrank ℝ E
  have hper : ∀ q : ℕ,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)‖ ^ 2 ≤
        fr ^ 2 *
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 := by
    intro q
    let F : M → ℝ := fun x => fr ^ 2 *
      riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
        ((CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)).toSection x)
    have hF : MeasureTheory.Integrable F
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
      dsimp only [F]
      exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
        (I := I) (M := M) g 1 (2 + q)
        (CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g))).const_mul _
    have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
      (I := I) (M := M) g 3 (4 + q)
      (CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU))
      F hF (fun x => by
        simpa only [F, fr] using
          deTurckLieCovariantDerivativeSecondOrderCoefficient_sub_l2 (I := I) (M := M) g gT gU q x)
    have hint : (∫ x,
        riemannianFiberNormSq (I := I) (M := M) g 1 (2 + q) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
            (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
              ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    dsimp only [F] at hsq
    rw [MeasureTheory.integral_const_mul, hint] at hsq
    exact hsq
  unfold covariantJetNormSq
  calc
    ∑ q ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 3 4 q
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)‖ ^ 2 ≤
      ∑ q ∈ Finset.range 2, fr ^ 2 *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 :=
      Finset.sum_le_sum fun q _ => hper q
    _ = fr ^ 2 * ∑ q ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
          (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
            ConnectionDifference.connectionDifferenceSection (I := I) gU g)‖ ^ 2 := by
      rw [Finset.mul_sum]

omit [I.Boundaryless] in
private theorem exists_metricComparisonEndomorphism_third_slot_covariantJetNormSq_two_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2)
        (_hP : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g P x u v =
            ccTensorBilin (I := I) g P x v u)
        (_htie : ∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v)
        (R : ℝ), 0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gm g)) ≤
        (C * (1 + R)) ^ 2 := by
  let A0 : SmoothCcTensor g 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) g g)
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 2 A0
  let fr : ℝ := Module.finrank ℝ E
  let Z : ℝ := 2 * (fr ^ 3 + J0)
  let C : ℝ := Real.sqrt Z
  have hJ0 : 0 ≤ J0 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g A0
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (by norm_num)
      (add_nonneg (by positivity) hJ0)
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro gm P hP htie R hR hP2
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  let A : SmoothCcTensor g 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gm g)
  have hpair : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * covariantJetNormSq (I := I) (M := M) g 2 P := by
    simpa only [A, A0, fr, sub_zero] using
      metricComparisonEndomorphism_third_slot_difference_covariantJetNormSq_two_le (I := I) (M := M) g gm g P
        (0 : SmoothCcTensor g 0 2) hP hzero htie hzeroTie
  have hpairR : covariantJetNormSq (I := I) (M := M) g 2 (A - A0) ≤
      fr ^ 3 * R ^ 2 :=
    hpair.trans (mul_le_mul_of_nonneg_left hP2 (by positivity))
  have hRdom : R ^ 2 ≤ (1 + R) ^ 2 := by nlinarith
  have hone : (1 : ℝ) ≤ (1 + R) ^ 2 := by
    nlinarith [sq_nonneg R]
  have hdom : 2 * (fr ^ 3 * R ^ 2 + J0) ≤
      Z * (1 + R) ^ 2 := by
    calc
      2 * (fr ^ 3 * R ^ 2 + J0) ≤
          2 * (fr ^ 3 * (1 + R) ^ 2 + J0 * (1 + R) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_left hRdom (by positivity))
            (by simpa only [mul_one] using
              mul_le_mul_of_nonneg_left hone hJ0))
          (by norm_num)
      _ = Z * (1 + R) ^ 2 := by
        simp only [Z]
        ring
  have hCsq : C ^ 2 = Z := by
    simpa only [C] using Real.sq_sqrt hZ
  have hAeq : A = (A - A0) + A0 := by module
  change covariantJetNormSq (I := I) (M := M) g 2 A ≤ (C * (1 + R)) ^ 2
  rw [hAeq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 ((A - A0) + A0) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (A - A0) +
          covariantJetNormSq (I := I) (M := M) g 2 A0) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 (A - A0) A0
    _ ≤ 2 * (fr ^ 3 * R ^ 2 + J0) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hpairR le_rfl) (by norm_num)
    _ ≤ Z * (1 + R) ^ 2 := hdom
    _ = (C * (1 + R)) ^ 2 := by
      rw [mul_pow, hCsq]

private theorem exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_raw_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ C21 C12 : ℝ, 0 ≤ C21 ∧ 0 ≤ C12 ∧
      ∀ gT gU : SmoothRiemannianMetric I M,
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        4 * C21 *
            covariantJetNormSq (I := I) (M := M) g 2
              (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg) *
            covariantJetNormSq (I := I) (M := M) g 1
              (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
                Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) +
          6 * C12 *
            covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) *
            covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
                deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) := by
  obtain ⟨C21, hC21, h21⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 4
  obtain ⟨C12, hC12, h12⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_one_le_one_two (I := I) (M := M) hDim g 0 3 4
  refine ⟨C21, C12, hC21, hC12, ?_⟩
  intro gT gU
  let X1 : SmoothCcTensor g 0 4 :=
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 0)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg)
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU))
  let X2 : SmoothCcTensor g 0 4 :=
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 1)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg))
  let X3 : SmoothCcTensor g 0 4 :=
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (deTurckLieBackgroundDifferencePermutations 2)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 4
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU)
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg))
  have hX1 : covariantJetNormSq (I := I) (M := M) g 1 X1 ≤
      C21 * covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg) *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
            Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) := by
    dsimp only [X1]
    rw [covariantJetNormSq_domDomCongrSection]
    exact h21 _ _
  have hX2 : covariantJetNormSq (I := I) (M := M) g 1 X2 ≤
      C12 * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
    dsimp only [X2]
    rw [covariantJetNormSq_domDomCongrSection]
    exact h12 _ _
  have hX3 : covariantJetNormSq (I := I) (M := M) g 1 X3 ≤
      C12 * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) *
        covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
    dsimp only [X3]
    rw [covariantJetNormSq_domDomCongrSection]
    exact h12 _ _
  have h12sum := Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1
    ((-1 : ℝ) • X1) X2
  have h123sum := Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1
    ((-1 : ℝ) • X1 + X2) X3
  have hneg : covariantJetNormSq (I := I) (M := M) g 1 ((-1 : ℝ) • X1) =
      covariantJetNormSq (I := I) (M := M) g 1 X1 := by
    rw [Analysis.Sobolev.covariantJetNormSq_smul]
    norm_num
  have hsum : covariantJetNormSq (I := I) (M := M) g 1
      (((-1 : ℝ) • X1 + X2) + X3) ≤
        4 * covariantJetNormSq (I := I) (M := M) g 1 X1 +
          4 * covariantJetNormSq (I := I) (M := M) g 1 X2 +
          2 * covariantJetNormSq (I := I) (M := M) g 1 X3 := by
    rw [hneg] at h12sum
    nlinarith
  rw [deTurckLieBackgroundDifferenceLoweredCoefficient_sub (I := I) (M := M) g gT gU g_bg]
  change covariantJetNormSq (I := I) (M := M) g 1
      (((-1 : ℝ) • X1 + X2) + X3) ≤ _
  nlinarith [hsum, hX1, hX2, hX3]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connectionDifferenceLoweredCc_sub_eq_metricLoweredConnectionDifference_sub
    (g gT gU : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT - Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU =
      metricLoweredConnectionDifference (I := I) (M := M) g gT g - metricLoweredConnectionDifference (I := I) (M := M) g gU g := by
  simp only [metricLoweredConnectionDifference]
  module

private lemma low_order_pairing_envelope_eq
    (k0 k1 w0 w1 s0 s1 A D : ℝ) :
    k0 * (w0 * D + w1 * A * D) + k1 * (s0 * D + s1 * A * D) =
      (k0 * w0 + k1 * s0) * D + (k0 * w1 + k1 * s1) * A * D := by
  ring

private lemma neg_smul_sub {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : V) :
    (-1 : ℝ) • X - (-1 : ℝ) • Y = (-1 : ℝ) • (X - Y) := by
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] in
private theorem operatorFieldComposition_sub_apply_bilinear
    (g : SmoothRiemannianMetric I M)
    (PT PU : SmoothCcTensor g 6 2) (XT XU : SmoothCcTensor g 2 6) :
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PT XT -
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU XU =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU (XT - XU) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 (PT - PU) XT := by
  rw [OperatorField.ccOperatorFieldComp_sub_right, OperatorField.operatorFieldComposition_sub_left]
  module

private lemma pairing_product_bound_split
    (C Pb fr Bc Cp N Bt D : ℝ) :
    2 * (C * Pb ^ 2 * (fr * Bc * D) ^ 2 +
        C * (Cp * N) ^ 2 * (fr * Bt) ^ 2) =
      (2 * C * Pb ^ 2 * (fr * Bc) ^ 2) * D ^ 2 +
        (2 * C * Cp ^ 2 * (fr * Bt) ^ 2) * N ^ 2 := by
  ring

private lemma pairing_product_coefficient_nonneg
    {P B D C A : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hA : 0 ≤ A) :
    0 ≤ P * (B * D + C * A) :=
  mul_nonneg hP (add_nonneg (mul_nonneg hB hD) (mul_nonneg hC hA))

private lemma pairing_product_coefficient_mul
    (P B D C A N : ℝ) :
    P * (B * (D * N) + (C * N) * A) =
      (P * (B * D + C * A)) * N := by
  ring

private theorem exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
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
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU)
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        (B0 R * D2 + B1 R * A * D2) ^ 2 := by
  obtain ⟨C21, C12, hC21, hC12, hraw⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_raw_bound (I := I) (M := M) hDim g g_bg
  obtain ⟨W0, W1, hW0, hW1, hw⟩ :=
    exists_metricLoweredConnectionDifference_covariantJetNormSq_one_sub_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  obtain ⟨S0, S1, hS0, hS1, hs⟩ :=
    exists_connectionSecondOrder_pairing_h1_bound (I := I) (M := M) hDim g hδ₀0 hδ₀
  let JA : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g g_bg)
  let JC : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg)
  let fr : ℝ := Module.finrank ℝ E
  let Q0 : ℝ := 4 * C21 * JA
  let Q1 : ℝ := 6 * C12 * JC * fr ^ 2
  let K0 : ℝ := Real.sqrt Q0
  let K1 : ℝ := Real.sqrt Q1
  let B0 : ℝ → ℝ := fun R => K0 * W0 R + K1 * S0 R
  let B1 : ℝ → ℝ := fun R => K0 * W1 R + K1 * S1 R
  have hJA : 0 ≤ JA := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hJC : 0 ≤ JC := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hQ0 : 0 ≤ Q0 := by
    dsimp only [Q0]
    exact mul_nonneg (mul_nonneg (by norm_num) hC21) hJA
  have hQ1 : 0 ≤ Q1 := by
    dsimp only [Q1]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC12) hJC) (sq_nonneg fr)
  have hK0 : 0 ≤ K0 := Real.sqrt_nonneg _
  have hK1 : 0 ≤ K1 := Real.sqrt_nonneg _
  have hK0sq : K0 ^ 2 = Q0 := by
    simpa only [K0] using Real.sq_sqrt hQ0
  have hK1sq : K1 ^ 2 = Q1 := by
    simpa only [K1] using Real.sq_sqrt hQ1
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R hR
    dsimp only [B0]
    exact add_nonneg (mul_nonneg hK0 (hW0 R hR))
      (mul_nonneg hK1 (hS0 R hR))
  · intro R hR
    dsimp only [B1]
    exact add_nonneg (mul_nonneg hK0 (hW1 R hR))
      (mul_nonneg hK1 (hS1 R hR))
  · intro gT gU T U hT hU hTtie hUtie
      δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 hR hA hD2 hU2 hT3 hTU2
    let X : ℝ := W0 R * D2 + W1 R * A * D2
    let Y : ℝ := S0 R * D2 + S1 R * A * D2
    have hX : 0 ≤ X := by
      dsimp only [X]
      exact add_nonneg
        (mul_nonneg (hW0 R hR) hD2)
        (mul_nonneg (mul_nonneg (hW1 R hR) hA) hD2)
    have hY : 0 ≤ Y := by
      dsimp only [Y]
      exact add_nonneg
        (mul_nonneg (hS0 R hR) hD2)
        (mul_nonneg (mul_nonneg (hS1 R hR) hA) hD2)
    have hlow : covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ X ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 1
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
              Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) =
          covariantJetNormSq (I := I) (M := M) g 1
            (metricLoweredConnectionDifference (I := I) (M := M) g gT g -
              metricLoweredConnectionDifference (I := I) (M := M) g gU g) := by
          rw [connectionDifferenceLoweredCc_sub_eq_metricLoweredConnectionDifference_sub (I := I) (M := M) g gT gU]
        _ ≤ X ^ 2 := by
          simpa only [X] using
            hw gT gU g T U hT hU hTtie hUtie
              hδT_le hδT0 hδT hδU_le hδU0 hδU
              R A D2 hR hA hD2 hU2 hT3 hTU2
    have hsec : covariantJetNormSq (I := I) (M := M) g 1
        (ConnectionDifference.connectionDifferenceSection (I := I) gT g -
          ConnectionDifference.connectionDifferenceSection (I := I) gU g) ≤ Y ^ 2 := by
      simpa only [Y] using
        hs gT gU T U hT hU hTtie hUtie
          hδT_le hδT0 hδT hδU_le hδU0 hδU
          R A D2 hR hA hD2 hU2 hT3 hTU2
    have harm : covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
          deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        fr ^ 2 * Y ^ 2 :=
      (deTurckLieCovariantDerivativeSecondOrderCoefficient_difference_covariantJetNormSq_one_le (I := I) (M := M) g gT gU).trans
        (mul_le_mul_of_nonneg_left hsec (sq_nonneg fr))
    have hout := hraw gT gU
    have hpart0 : Q0 * covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
          Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) ≤ Q0 * X ^ 2 :=
      mul_le_mul_of_nonneg_left hlow hQ0
    have hbase1 : 0 ≤ 6 * C12 * JC :=
      mul_nonneg (mul_nonneg (by norm_num) hC12) hJC
    have hpart1 : (6 * C12 * JC) *
        covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
            deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
        Q1 * Y ^ 2 := by
      calc
        (6 * C12 * JC) * covariantJetNormSq (I := I) (M := M) g 1
            (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
              deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) ≤
          (6 * C12 * JC) * (fr ^ 2 * Y ^ 2) :=
            mul_le_mul_of_nonneg_left harm hbase1
        _ = Q1 * Y ^ 2 := by
          simp only [Q1, mul_assoc]
    have hquad : covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        Q0 * X ^ 2 + Q1 * Y ^ 2 := by
      have hout' : covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
          Q0 * covariantJetNormSq (I := I) (M := M) g 1
              (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gT -
                Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g gU) +
            (6 * C12 * JC) * covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gT -
                deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gU) := by
        simpa only [Q0, JA, JC] using hout
      exact hout'.trans (add_le_add hpart0 hpart1)
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
        Q0 * X ^ 2 + Q1 * Y ^ 2 := hquad
      _ = (K0 * X) ^ 2 + (K1 * Y) ^ 2 := by
        rw [mul_pow, mul_pow, hK0sq, hK1sq]
      _ ≤ (K0 * X + K1 * Y) ^ 2 := by
        exact DifferentialGeometry.Analysis.sq_add_sq_le_sq_add_of_nonneg
          (mul_nonneg hK0 hX) (mul_nonneg hK1 hY)
      _ = (B0 R * D2 + B1 R * A * D2) ^ 2 := by
        rw [low_order_pairing_envelope_eq]

private theorem exists_deTurckLieBackgroundDifferenceLoweredCoefficient_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δT : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) ≤
        2 * ((B0 0 * A + B1 0 * A * A) ^ 2 +
          covariantJetNormSq (I := I) (M := M) g 1
            (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg)) := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT T hT hTtie δT hδT_le hδT0 hδT A hA hT3
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hzeroOp : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) 0 := by
    intro x v w
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    norm_num
  have hpair0 : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg) ≤
      (B0 0 * A + B1 0 * A * A) ^ 2 := by
    have hz2 : covariantJetNormSq (I := I) (M := M) g 2
        (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
      rw [DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_zero]
      norm_num
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
        (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
      simpa only [sub_zero] using hT2
    exact hpair gT g T (0 : SmoothCcTensor g 0 2)
        hT hzero hTtie hzeroTie
        hδT_le hδT0 hδT hδ₀0 (by norm_num)
        hzeroOp
        0 A A (by norm_num) hA hA hz2 hT3 hTU2
  have hdecomp : deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg =
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg) +
      deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg := by
    module
  rw [hdecomp]
  exact (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hpair0 le_rfl) (by norm_num))

private theorem exists_deTurckLieBackgroundDifferenceCoefficient_difference_raw_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ gT gU : SmoothRiemannianMetric I M,
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤
        8 * C *
          (covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
                (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
            covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
                deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) +
           covariantJetNormSq (I := I) (M := M) g 2
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
                  (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
                Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
                  (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
            covariantJetNormSq (I := I) (M := M) g 1
              (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg)) := by
  obtain ⟨C, hC, happ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 0 4 4
  refine ⟨C, hC, ?_⟩
  intro gT gU
  let ST : SmoothCcTensor g 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gT g)
  let SU : SmoothCcTensor g 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
      (metricComparisonEndomorphismField (I := I) (M := M) gU g)
  let LT : SmoothCcTensor g 0 4 :=
    deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg
  let LU : SmoothCcTensor g 0 4 :=
    deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg
  let HT : SmoothCcTensor g 0 4 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 4 4 ST LT
  let HU : SmoothCcTensor g 0 4 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU LU
  have hhalf : HT - HU =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU (LT - LU) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 4 4 (ST - SU) LT := by
    dsimp only [HT, HU]
    rw [OperatorField.ccOperatorFieldComp_sub_right, OperatorField.operatorFieldComposition_sub_left]
    module
  have hterm0 : covariantJetNormSq (I := I) (M := M) g 1
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 4 4 SU (LT - LU)) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 SU *
        covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) :=
    happ SU (LT - LU)
  have hterm1 : covariantJetNormSq (I := I) (M := M) g 1
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 4 4 (ST - SU) LT) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
        covariantJetNormSq (I := I) (M := M) g 1 LT :=
    happ (ST - SU) LT
  have hhalfJ : covariantJetNormSq (I := I) (M := M) g 1 (HT - HU) ≤
      2 * (C * covariantJetNormSq (I := I) (M := M) g 2 SU *
          covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) +
        C * covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
          covariantJetNormSq (I := I) (M := M) g 1 LT) := by
    rw [hhalf]
    exact (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hterm0 hterm1) (by norm_num))
  have hcore : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
      deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg =
      Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
        (HT - HU) := by
    rw [deTurckLieBackgroundDifferenceCoefficient, deTurckLieBackgroundDifferenceCoefficient]
    change (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HT + HT) -
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) HU + HU) = _
    rw [domDomCongrSection_sub]
    module
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) =
      covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU) +
          (HT - HU)) := by rw [hcore]
    _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 4) 1) (HT - HU)) +
        covariantJetNormSq (I := I) (M := M) g 1 (HT - HU)) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _
    _ = 4 * covariantJetNormSq (I := I) (M := M) g 1 (HT - HU) := by
      rw [covariantJetNormSq_domDomCongrSection]
      ring
    _ ≤ 4 * (2 * (C * covariantJetNormSq (I := I) (M := M) g 2 SU *
          covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) +
        C * covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
          covariantJetNormSq (I := I) (M := M) g 1 LT)) :=
      mul_le_mul_of_nonneg_left hhalfJ (by norm_num)
    _ = 8 * C *
        (covariantJetNormSq (I := I) (M := M) g 2 SU *
            covariantJetNormSq (I := I) (M := M) g 1 (LT - LU) +
          covariantJetNormSq (I := I) (M := M) g 2 (ST - SU) *
            covariantJetNormSq (I := I) (M := M) g 1 LT) := by ring

private theorem exists_deTurckLieBackgroundDifferenceCoefficient_difference_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R A : ℝ, 0 ≤ B R A) ∧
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
        (R A D2 : ℝ),
        0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤
        (B R A * D2) ^ 2 := by
  obtain ⟨C, hC, hraw⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_difference_raw_bound (I := I) (M := M) hDim g g_bg
  obtain ⟨Cr, hCr, hrev⟩ := exists_metricComparisonEndomorphism_third_slot_covariantJetNormSq_two_bound (I := I) (M := M) g
  obtain ⟨P0, P1, hP0, hP1, hpair⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  obtain ⟨D0, D1, hD0, hD1, hbdd⟩ :=
    exists_deTurckLieBackgroundDifferenceLoweredCoefficient_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  let fr : ℝ := Module.finrank ℝ E
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 1
    (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g g g_bg)
  let Q : ℝ → ℝ → ℝ → ℝ := fun R A D2 =>
    8 * C *
      ((Cr * (1 + R)) ^ 2 *
          (P0 R * D2 + P1 R * A * D2) ^ 2 +
        fr ^ 3 * D2 ^ 2 *
          (2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0)))
  let K : ℝ → ℝ → ℝ := fun R A =>
    8 * C *
      ((Cr * (1 + R)) ^ 2 * (P0 R + P1 R * A) ^ 2 +
        fr ^ 3 *
          (2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0)))
  let B : ℝ → ℝ → ℝ := fun R A => Real.sqrt (K R A)
  refine ⟨B, fun R A => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    R A D2 hR hA hD2 hU2 hT3 hTU2
  have hSU : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Cr * (1 + R)) ^ 2 :=
    hrev gU U hU hUtie R hR hU2
  have hSD : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      fr ^ 3 * D2 ^ 2 :=
    (metricComparisonEndomorphism_third_slot_difference_covariantJetNormSq_two_le (I := I) (M := M) g gT gU T U
      hT hU hTtie hUtie).trans
      (mul_le_mul_of_nonneg_left hTU2 (by positivity))
  have hLP : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
      (P0 R * D2 + P1 R * A * D2) ^ 2 :=
    hpair gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 hR hA hD2 hU2 hT3 hTU2
  have hLT : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) ≤
      2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0) := by
    simpa only [J0] using
      hbdd gT T hT hTtie hδT_le hδT0 hδT A hA hT3
  have hSU0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
        (metricComparisonEndomorphismField (I := I) (M := M) gU g)) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hLP0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hSD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
        Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
          (metricComparisonEndomorphismField (I := I) (M := M) gU g)) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hLT0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hRU : 0 ≤ (Cr * (1 + R)) ^ 2 := sq_nonneg _
  have hRP : 0 ≤ (P0 R * D2 + P1 R * A * D2) ^ 2 := sq_nonneg _
  have hRD : 0 ≤ fr ^ 3 * D2 ^ 2 := by positivity
  have hRL : 0 ≤ 2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0) := by
    have hJ0 : 0 ≤ J0 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
    exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) hJ0)
  have hprod0 :
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
        covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gU g_bg) ≤
      (Cr * (1 + R)) ^ 2 *
        (P0 R * D2 + P1 R * A * D2) ^ 2 :=
    (mul_le_mul_of_nonneg_right hSU hLP0).trans
      (mul_le_mul_of_nonneg_left hLP hRU)
  have hprod1 :
      covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
              (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
            Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
              (metricComparisonEndomorphismField (I := I) (M := M) gU g)) *
        covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceLoweredCoefficient (I := I) (M := M) g gT g_bg) ≤
      fr ^ 3 * D2 ^ 2 *
        (2 * ((D0 0 * A + D1 0 * A * A) ^ 2 + J0)) :=
    (mul_le_mul_of_nonneg_right hSD hLT0).trans
      (mul_le_mul_of_nonneg_left hLT hRD)
  have hout := hraw gT gU
  have hcoef : 0 ≤ 8 * C := mul_nonneg (by norm_num) hC
  have hmain : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤ Q R A D2 := by
    exact hout.trans
      (mul_le_mul_of_nonneg_left (add_le_add hprod0 hprod1) hcoef)
  have hK : 0 ≤ K R A := by
    dsimp only [K]
    exact mul_nonneg hcoef
      (add_nonneg (mul_nonneg hRU (sq_nonneg _))
        (mul_nonneg (by positivity) hRL))
  have hBsq : (B R A) ^ 2 = K R A := by
    simpa only [B] using Real.sq_sqrt hK
  have hQeq : Q R A D2 = K R A * D2 ^ 2 := by
    dsimp only [Q, K]
    ring
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤ Q R A D2 := hmain
    _ = K R A * D2 ^ 2 := hQeq
    _ = (B R A * D2) ^ 2 := by rw [mul_pow, hBsq]

private noncomputable def deTurckLieBackgroundDifferencePairTrace
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    SmoothCcTensor g 2 6 :=
  Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 deTurckLieCovariantDerivativePairTracePermutation
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 S)

omit [I.Boundaryless] in
private theorem covariantJetNormSq_one_slotExtend_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 1
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1 S := by
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g (r + 1) (s + 1) i
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s S)‖ ^ 2 ≤
      ∑ i ∈ Finset.range 2, (Module.finrank ℝ E : ℝ) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g r s i S‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        iteratedCovGrad_slotExtend_norm_sq_le (I := I) (M := M) g r s i S
    _ = (Module.finrank ℝ E : ℝ) *
        ∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g r s i S‖ ^ 2 := by
      rw [Finset.mul_sum]

omit [I.Boundaryless] in
private theorem covariantJetNormSq_one_slotExtendIter_two_le
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    covariantJetNormSq (I := I) (M := M) g 1
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 S) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 1 S := by
  change covariantJetNormSq (I := I) (M := M) g 1
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4 S)) ≤ _
  have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4 S) :=
      covariantJetNormSq_one_slotExtend_le (I := I) (M := M) g 1 5 _
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          covariantJetNormSq (I := I) (M := M) g 1 S) :=
      mul_le_mul_of_nonneg_left
        (covariantJetNormSq_one_slotExtend_le (I := I) (M := M) g 0 4 S) hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 1 S := by ring

omit [I.Boundaryless] in
private theorem covariantJetNormSq_one_rsDomDomCongrSection
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g r s σ S) =
      covariantJetNormSq (I := I) (M := M) g 1 S := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedCovGrad_rsDomDomCongrSection_norm_sq (I := I) (M := M) g σ S i

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem deTurckLieBackgroundDifferencePairTrace_sub
    (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 0 4) :
    deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g (A - B) =
      deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g A -
        deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g B := by
  unfold deTurckLieBackgroundDifferencePairTrace
  rw [DifferentialGeometry.Analysis.Calculus.CovariantDerivative.slotExtendIter_sub, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongr_sub]

omit [I.Boundaryless] in
private theorem covariantJetNormSq_one_deTurckLieBackgroundDifferencePairTrace_le
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 4) :
    covariantJetNormSq (I := I) (M := M) g 1
        (deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g S) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 1 S := by
  unfold deTurckLieBackgroundDifferencePairTrace
  rw [covariantJetNormSq_one_rsDomDomCongrSection]
  exact covariantJetNormSq_one_slotExtendIter_two_le (I := I) (M := M) g S

private theorem exists_deTurckLieBackgroundDifferenceCoefficient_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (gT : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        {δT : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) ≤
        (B A) ^ 2 := by
  obtain ⟨P, hP, hpair⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  let J0 : ℝ := covariantJetNormSq (I := I) (M := M) g 1
    (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg)
  let Q : ℝ → ℝ := fun A => 2 * ((P 0 A * A) ^ 2 + J0)
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hJ0 : 0 ≤ J0 := Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hQ : ∀ A : ℝ, 0 ≤ Q A := by
    intro A
    exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) hJ0)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro gT T hT hTtie δT hδT_le hδT0 hδT A hA hT3
  have hzero : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x u v =
        ccTensorBilin (I := I) g (0 : SmoothCcTensor g 0 2) x v u := by
    intro x u v
    rw [Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    ring
  have hzeroOp : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) 0 := by
    intro x v w
    rw [ccTensorBilinSymm_apply, Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero,
      Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_zero]
    norm_num
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ A ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega) T).trans hT3
  have hz2 : covariantJetNormSq (I := I) (M := M) g 2
      (0 : SmoothCcTensor g 0 2) ≤ (0 : ℝ) ^ 2 := by
    rw [DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_zero]
    norm_num
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2
      (T - (0 : SmoothCcTensor g 0 2)) ≤ A ^ 2 := by
    simpa only [sub_zero] using hT2
  have hpair0 : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg) ≤
      (P 0 A * A) ^ 2 :=
    hpair gT g T (0 : SmoothCcTensor g 0 2)
      hT hzero hTtie hzeroTie
      hδT_le hδT0 hδT hδ₀0 (by norm_num) hzeroOp
      0 A A (by norm_num) hA hA hz2 hT3 hTU2
  have hdecomp : deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg =
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg) +
      deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g g g_bg := by
    module
  have hmain : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) ≤ Q A := by
    rw [hdecomp]
    exact (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add hpair0 le_rfl) (by norm_num))
  have hBsq : (B A) ^ 2 = Q A := by
    simpa only [B] using Real.sq_sqrt (hQ A)
  rw [hBsq]
  exact hmain

theorem exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_one_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ : ℝ, ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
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
        ∀ (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      let N := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 1
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g_bg -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g_bg -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) ≤
        (B0 R A * D2 + B1 A * N) ^ 2 := by
  obtain ⟨C, hC, happ⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  obtain ⟨Bc, hBc, hcore⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_difference_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  obtain ⟨Bt, hBt, hcoreBdd⟩ :=
    exists_deTurckLieBackgroundDifferenceCoefficient_first_order_bound (I := I) (M := M) hDim g g_bg hδ₀0 hδ₀
  obtain ⟨ρp, Cp, hρp, hCp, htracePair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLiePairTrace_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, Pb, hρb, hPb, htraceBdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLiePairTrace_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let fr : ℝ := Module.finrank ℝ E
  let ρ : ℝ := min ρp ρb
  let K0 : ℝ → ℝ → ℝ := fun R A =>
    2 * C * Pb ^ 2 * (fr * Bc R A) ^ 2
  let K1 : ℝ → ℝ := fun A =>
    2 * C * Cp ^ 2 * (fr * Bt A) ^ 2
  let B0 : ℝ → ℝ → ℝ := fun R A => Real.sqrt (K0 R A)
  let B1 : ℝ → ℝ := fun A => Real.sqrt (K1 A)
  have hρ : 0 < ρ := lt_min hρp hρb
  refine ⟨ρ, B0, B1, hρ, fun R A => Real.sqrt_nonneg _,
    fun A => Real.sqrt_nonneg _, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    hTHs hUHs R A D2 hR hA hD2 hU2 hT3 hTU2
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let PT : SmoothCcTensor g 6 2 :=
    cometricDoublePairTraceCoefficient (I := I) (M := M) g gT
  let PU : SmoothCcTensor g 6 2 :=
    cometricDoublePairTraceCoefficient (I := I) (M := M) g gU
  let XT : SmoothCcTensor g 2 6 :=
    deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg)
  let XU : SmoothCcTensor g 2 6 :=
    deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg)
  let YT : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PT XT
  let YU : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU XU
  let FT : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g_bg -
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g
  let FU : SmoothCcTensor g 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g_bg -
      deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g
  have hFT : FT = (-1 : ℝ) • YT := by
    dsimp only [FT, YT, PT, XT]
    simpa only [deTurckLieBackgroundDifferencePairTrace] using
      (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g g_bg gT)
  have hFU : FU = (-1 : ℝ) • YU := by
    dsimp only [FU, YU, PU, XU]
    simpa only [deTurckLieBackgroundDifferencePairTrace] using
      (deTurckLieConnectionDifferenceDerivative_backgroundDifference_eq (I := I) (M := M) g g_bg gU)
  have hFsub : FT - FU = (-1 : ℝ) • (YT - YU) := by
    rw [hFT, hFU]
    exact neg_smul_sub YT YU
  have hYsub : YT - YU =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 PU (XT - XU) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2 (PT - PU) XT := by
    dsimp only [YT, YU]
    exact operatorFieldComposition_sub_apply_bilinear (I := I) (M := M) g PT PU XT XU
  have hXsub : XT - XU =
      deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
          deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) := by
    simpa only [XT, XU] using
      (deTurckLieBackgroundDifferencePairTrace_sub (I := I) (M := M) g
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg)
        (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg)).symm
  have hTHsp : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρp := hTHs.trans (min_le_left _ _)
  have hUHsp : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρp := hUHs.trans (min_le_left _ _)
  have hTHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρb := hTHs.trans (min_le_right _ _)
  have hUHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρb := hUHs.trans (min_le_right _ _)
  have hPU : covariantJetNormSq (I := I) (M := M) g 2 PU ≤ Pb ^ 2 := by
    simpa only [PU] using htraceBdd U gU hUtie hUHsb
  have hPD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
      (Cp * N) ^ 2 := by
    simpa only [PT, PU, N] using
      htracePair T U gT gU hTtie hUtie hTHsp hUHsp
  have hcoreD : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
        deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) ≤
      (Bc R A * D2) ^ 2 :=
    hcore gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU
      R A D2 hR hA hD2 hU2 hT3 hTU2
  have hcoreT : covariantJetNormSq (I := I) (M := M) g 1
      (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) ≤ (Bt A) ^ 2 :=
    hcoreBdd gT T hT hTtie hδT_le hδT0 hδT A hA hT3
  have hXD : covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) ≤
      (fr * Bc R A * D2) ^ 2 := by
    rw [hXsub]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
              deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg)) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg -
            deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gU g_bg) :=
        covariantJetNormSq_one_deTurckLieBackgroundDifferencePairTrace_le (I := I) (M := M) g _
      _ ≤ fr ^ 2 * (Bc R A * D2) ^ 2 :=
        mul_le_mul_of_nonneg_left hcoreD (sq_nonneg _)
      _ = (fr * Bc R A * D2) ^ 2 := by
        simp only [mul_pow, mul_assoc]
  have hXT : covariantJetNormSq (I := I) (M := M) g 1 XT ≤
      (fr * Bt A) ^ 2 := by
    dsimp only [XT]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferencePairTrace (I := I) (M := M) g
            (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg)) ≤
        fr ^ 2 * covariantJetNormSq (I := I) (M := M) g 1
          (deTurckLieBackgroundDifferenceCoefficient (I := I) (M := M) g gT g_bg) :=
        covariantJetNormSq_one_deTurckLieBackgroundDifferencePairTrace_le (I := I) (M := M) g _
      _ ≤ fr ^ 2 * (Bt A) ^ 2 :=
        mul_le_mul_of_nonneg_left hcoreT (sq_nonneg _)
      _ = (fr * Bt A) ^ 2 := by rw [mul_pow]
  have hPU0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 PU :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hPD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hXD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hXT0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 XT :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g _
  have hprod0 : C * covariantJetNormSq (I := I) (M := M) g 2 PU *
        covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) ≤
      C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPU hC) hXD0).trans
      (mul_le_mul_of_nonneg_left hXD
        (mul_nonneg hC (sq_nonneg _)))
  have hprod1 : C * covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) *
        covariantJetNormSq (I := I) (M := M) g 1 XT ≤
      C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hPD hC) hXT0).trans
      (mul_le_mul_of_nonneg_left hXT
        (mul_nonneg hC (sq_nonneg _)))
  have hYraw : covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) ≤
      2 * (C * covariantJetNormSq (I := I) (M := M) g 2 PU *
            covariantJetNormSq (I := I) (M := M) g 1 (XT - XU) +
        C * covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) *
            covariantJetNormSq (I := I) (M := M) g 1 XT) := by
    rw [hYsub]
    exact (Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _).trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (happ PU (XT - XU)) (happ (PT - PU) XT))
        (by norm_num))
  have hY : covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) ≤
      2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
        C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) :=
    hYraw.trans
      (mul_le_mul_of_nonneg_left (add_le_add hprod0 hprod1) (by norm_num))
  have hK0 : 0 ≤ K0 R A := by
    dsimp only [K0]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
      (sq_nonneg _)
  have hK1 : 0 ≤ K1 A := by
    dsimp only [K1]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _))
      (sq_nonneg _)
  have hB0sq : (B0 R A) ^ 2 = K0 R A := by
    simpa only [B0] using Real.sq_sqrt hK0
  have hB1sq : (B1 A) ^ 2 = K1 A := by
    simpa only [B1] using Real.sq_sqrt hK1
  have hsplitSq :
      2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
          C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) =
        (B0 R A * D2) ^ 2 + (B1 A * N) ^ 2 := by
    calc
      2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
          C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) =
        K0 R A * D2 ^ 2 + K1 A * N ^ 2 := by
          simpa only [K0, K1] using
            pairing_product_bound_split C Pb fr (Bc R A) Cp N (Bt A) D2
      _ = (B0 R A) ^ 2 * D2 ^ 2 + (B1 A) ^ 2 * N ^ 2 := by
        rw [hB0sq, hB1sq]
      _ = (B0 R A * D2) ^ 2 + (B1 A * N) ^ 2 := by
        rw [mul_pow, mul_pow]
  have hN : 0 ≤ N := norm_nonneg _
  have hZ0 : 0 ≤ B0 R A * D2 :=
    mul_nonneg (Real.sqrt_nonneg _) hD2
  have hZ1 : 0 ≤ B1 A * N :=
    mul_nonneg (Real.sqrt_nonneg _) hN
  have hFjet : covariantJetNormSq (I := I) (M := M) g 1 (FT - FU) =
      covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) := by
    rw [hFsub]
    simpa only [neg_one_sq, one_mul] using
      (Analysis.Sobolev.covariantJetNormSq_smul (I := I) (M := M) g 1 (-1 : ℝ) (YT - YU))
  change covariantJetNormSq (I := I) (M := M) g 1 (FT - FU) ≤
    (B0 R A * D2 + B1 A * N) ^ 2
  rw [hFjet]
  calc
    covariantJetNormSq (I := I) (M := M) g 1 (YT - YU) ≤
        2 * (C * Pb ^ 2 * (fr * Bc R A * D2) ^ 2 +
          C * (Cp * N) ^ 2 * (fr * Bt A) ^ 2) := hY
    _ = (B0 R A * D2) ^ 2 + (B1 A * N) ^ 2 := hsplitSq
    _ ≤ (B0 R A * D2 + B1 A * N) ^ 2 := by
      exact DifferentialGeometry.Analysis.sq_add_sq_le_sq_add_of_nonneg hZ0 hZ1

omit [I.Boundaryless] in
private theorem covariantJetNormSq_one_slotInsertEndoCc_le
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 ≤
      ∑ i ∈ Finset.range 2, (Module.finrank ℝ E : ℝ) ^ s *
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_slotInsertEndoCc_normSq_le (I := I) (M := M) g s i Λ
    _ = (Module.finrank ℝ E : ℝ) ^ s *
        ∑ i ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
      rw [Finset.mul_sum]

omit [I.Boundaryless] in
private theorem covariantJetNormSq_one_symmetrizedSlotInsertion_le
    (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g 1
        (symmetrizedSlotInsertion (I := I) (M := M) g Λ) ≤
      4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  let X : SmoothCcTensor g 2 2 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y : SmoothCcTensor g 2 2 :=
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 2
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 2
        (Equiv.swap (0 : Fin 2) 1) X)
      (Equiv.swap (0 : Fin 2) 1)
  have hY : covariantJetNormSq (I := I) (M := M) g 1 Y =
      covariantJetNormSq (I := I) (M := M) g 1 X := by
    dsimp only [Y]
    rw [covariantJetNormSq_reindexCoefficientInputSlots, covariantJetNormSq_one_rsDomDomCongrSection]
  have hX : covariantJetNormSq (I := I) (M := M) g 1 X ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
    simpa only [X, pow_one] using
      covariantJetNormSq_one_slotInsertEndoCc_le (I := I) (M := M) g 1 Λ
  change covariantJetNormSq (I := I) (M := M) g 1 (X + Y) ≤ _
  calc
    covariantJetNormSq (I := I) (M := M) g 1 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 1 X +
          covariantJetNormSq (I := I) (M := M) g 1 Y) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 X Y
    _ = 4 * covariantJetNormSq (I := I) (M := M) g 1 X := by
      rw [hY]
      ring
    _ ≤ 4 * ((Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)) :=
      mul_le_mul_of_nonneg_left hX (by norm_num)
    _ = 4 * (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g 1
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem symmetrizedSlotInsertion_sub
    (g : SmoothRiemannianMetric I M)
    (Λ Γ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    symmetrizedSlotInsertion (I := I) (M := M) g (Λ - Γ) =
      symmetrizedSlotInsertion (I := I) (M := M) g Λ -
        symmetrizedSlotInsertion (I := I) (M := M) g Γ := by
  unfold symmetrizedSlotInsertion
  dsimp only
  rw [EndomorphismInsertion.slotInsertEndoCc_sub]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongr_sub, reindexCoefficientInputSlots_sub]
  module

private noncomputable def deTurckInsertionCorrectionEndomorphism
    (g gm g_bg : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) :=
  (DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) gm g_bg -
      DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismSection (I := I) (M := M) gm g) +
    LieCorrection.ZeroOrder.Coefficient.endoDiffSection (I := I) (M := M) g gm g_bg

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma deTurckInsertionCorrectionEndomorphism_apply
    (g gm g_bg : SmoothRiemannianMetric I M) (x : M) :
    deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg x =
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) gm g_bg x -
        Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) gm g x) +
      (lieCorrectionZeroNEndo (I := I) g gm g_bg x -
        lieCorrectionZeroNEndo (I := I) g gm g x) := by
  rw [deTurckInsertionCorrectionEndomorphism]
  change (_ - _) + LieCorrection.ZeroOrder.Coefficient.endoDiffSection (I := I) (M := M) g gm g_bg x = _
  have hdiff : LieCorrection.ZeroOrder.Coefficient.endoDiffSection (I := I) (M := M) g gm g_bg x =
      lieCorrectionZeroNEndo (I := I) g gm g_bg x -
        lieCorrectionZeroNEndo (I := I) g gm g x := by
    change DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) gm g : ∀ b : M, TangentSpace I b) x) -
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) gm g_bg : ∀ b : M, TangentSpace I b) x) = _
    exact (nEndo_diff (I := I) (M := M) g gm g_bg x).symm
  rw [hdiff]
  simp only [DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismSection_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem deTurckLieInsertionCorrection_eq_symmetrizedSlotInsertion
    (g gm g_bg : SmoothRiemannianMetric I M) :
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gm g) =
      symmetrizedSlotInsertion (I := I) (M := M) g
        (deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  let Λ := deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg
  let X := Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1 Λ
  let Y := Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 2
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 2
      (Equiv.swap (0 : Fin 2) 1) X)
    (Equiv.swap (0 : Fin 2) 1)
  have hsum :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (X + Y).toSection x) D =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x) D +
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        Y.toSection x) D := rfl
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
            lieCorrectionZeroInsertion (I := I) (M := M) g gm g)).toSection x) D) m =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (X + Y).toSection x) D) m
  rw [hsum, Tensor0SSpace.toModel_add, add_apply]
  rw [show
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g_bg -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gm g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gm g_bg -
            lieCorrectionZeroInsertion (I := I) (M := M) g gm g)).toSection x) D =
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCovariantDerivativeInsertionFib (I := I) gm g_bg x D -
          Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCovariantDerivativeInsertionFib (I := I) gm g x D) +
        (lieCorrectionZeroInsertionFib (I := I) g gm g_bg x D -
          lieCorrectionZeroInsertionFib (I := I) g gm g x D) from rfl]
  rw [Tensor0SSpace.toModel_add, add_apply,
    Tensor0SSpace.toModel_sub, sub_apply,
    Tensor0SSpace.toModel_sub, sub_apply]
  rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) gm g_bg x D m,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCovariantDerivativeInsertionFib_toModel (I := I) gm g x D m,
    lieCorrectionZeroInsertionFib_toModel (I := I) g gm g_bg x D m,
    lieCorrectionZeroInsertionFib_toModel (I := I) g gm g x D m]
  have hX :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x) D =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 0 x (Λ x) D := rfl
  rw [hX, slotInsertEndoFib_apply_eval]
  have hY :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        Y.toSection x) D =
      Tensor.reindexCoefficientInputSlotsFiber (I := I) 2 2 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 2
            (Equiv.swap (0 : Fin 2) 1) X).toSection x) D := rfl
  rw [hY, Tensor.reindexCoefficientInputSlotsFiber_apply]
  rw [show
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 2
          (Equiv.swap (0 : Fin 2) 1) X).toSection x) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        rsDomDomCongr (I := I) (M := M) (Equiv.swap (0 : Fin 2) 1)
          (X.toSection x)) from by
        rw [Tensor.rsDomDomCongrSection_toSection]]
  rw [toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hX' :
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        X.toSection x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr
            (Equiv.swap (0 : Fin 2) 1) (Tensor0SSpace.toModel D))) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 0 x (Λ x)
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr
            (Equiv.swap (0 : Fin 2) 1) (Tensor0SSpace.toModel D))) := rfl
  rw [hX', slotInsertEndoFib_apply_eval,
    Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  have harg :
      (fun k => Function.update
        (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0
        (tangentLinearMapToModel (Λ x)
          ((fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) 0))
        ((Equiv.swap (0 : Fin 2) 1) k)) =
      Function.update m 1 (tangentLinearMapToModel (Λ x) (m 1)) := by
    funext k
    have hswap0 : (Equiv.swap (0 : Fin 2) 1) 0 = 1 :=
      Equiv.swap_apply_left 0 1
    have hswap1 : (Equiv.swap (0 : Fin 2) 1) 1 = 0 :=
      Equiv.swap_apply_right 0 1
    simp only [Function.update_apply]
    rw [hswap0, Equiv.swap_apply_self]
    have hcond : ((Equiv.swap (0 : Fin 2) 1) k = 0) = (k = 1) := by
      apply propext
      constructor
      · intro h
        have h2 := congrArg (Equiv.swap (0 : Fin 2) 1) h
        rwa [Equiv.swap_apply_self, hswap0] at h2
      · intro h
        rw [h, hswap1]
    simp only [hcond]
  rw [harg]
  have hΛ := deTurckInsertionCorrectionEndomorphism_apply (I := I) (M := M) g gm g_bg x
  dsimp only [Λ] at hΛ ⊢
  rw [hΛ]
  have hmodel_add (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
      tangentLinearMapToModel (A + B) =
        tangentLinearMapToModel A + tangentLinearMapToModel B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tangentLinearMapToModel_apply, add_apply, map_add]
  have hmodel_sub (A B : TangentSpace I x →L[ℝ] TangentSpace I x) :
      tangentLinearMapToModel (A - B) =
        tangentLinearMapToModel A - tangentLinearMapToModel B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [tangentLinearMapToModel_apply, sub_apply, map_sub]
  rw [hmodel_add, hmodel_sub, hmodel_sub]
  simp only [add_apply,
    sub_apply,
    ContinuousMultilinearMap.map_update_add,
    ContinuousMultilinearMap.map_update_sub]
  simp only [sub_eq_add_neg, neg_add_rev]
  ac_rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem slotInsertEndoCc_zero_deTurckInsertionCorrectionEndomorphism
    (g gm g_bg : SmoothRiemannianMetric I M) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
        (deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gm g_bg) =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
        (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g_bg -
          deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g) := by
  rw [deTurckInsertionCorrectionEndomorphism, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_add, EndomorphismInsertion.slotInsertEndoCc_sub]
  change (DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g gm g_bg -
      DeTurckRicci.VectorField.deTurckVectorFieldCovariantDerivativeEndomorphismInsert (I := I) (M := M) g gm g) +
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
      (LieCorrection.ZeroOrder.Coefficient.endoDiffSection (I := I) (M := M) g gm g_bg) = _
  rw [LieCorrection.ZeroOrder.Coefficient.endoDiffSection, EndomorphismInsertion.slotInsertEndoCc_sub,
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
    deTurckVectorFieldCovariantDerivativeEndomorphismInsert_eq_cometricRaise_lowered,
    EndomorphismInsertion.connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise,
    EndomorphismInsertion.connectionDifferenceDeTurckVectorFieldInsert_eq_cometricRaise]
  rw [deTurckVectorFieldCovariantDerivativeLowered, deTurckVectorFieldCovariantDerivativeLowered,
    DifferentialGeometry.Analysis.Spectral.cometricRaiseSlot0Field_add_at_zero,
    DifferentialGeometry.Analysis.Spectral.cometricRaiseSlot0Field_add_at_zero,
    DifferentialGeometry.Analysis.Sobolev.raise_sub]
  module

private theorem exists_deTurckVectorFieldCovector_backgroundDifference_pairing_second_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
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
        covariantJetNormSq (I := I) (M := M) g 2
            ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
                deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
              (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
                deTurckVectorFieldCovector (I := I) (M := M) g gU g)) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨Ca, hCa, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 3 1
  obtain ⟨ρ, Ct, hρ, _hCt, htrace⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceOne_pairing_h2_bound (I := I) (M := M) hDim g
  let P : SmoothCcTensor g 0 3 :=
    Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g -
      Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg
  let JP : ℝ := covariantJetNormSq (I := I) (M := M) g 2 P
  let K : ℝ := Ca * Ct ^ 2 * JP
  let C : ℝ := Real.sqrt K
  have hJP : 0 ≤ JP := by
    dsimp only [JP]
    exact Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g P
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg hCa (sq_nonneg _)) hJP
  have hCsq : C ^ 2 = K := by
    simpa only [C] using Real.sq_sqrt hK
  refine ⟨ρ, C, hρ, Real.sqrt_nonneg _, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let Φ : SmoothCcTensor g 3 1 :=
    reindexedPureTrace (I := I) (M := M) g gT 1 (Equiv.refl _) -
      reindexedPureTrace (I := I) (M := M) g gU 1 (Equiv.refl _)
  have hΦ : covariantJetNormSq (I := I) (M := M) g 2 Φ ≤
      (Ct * N) ^ 2 := by
    dsimp only [Φ, N]
    rw [reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    exact htrace T U gT gU hTtie hUtie hTHs hUHs
  have hprod : Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ * JP ≤
      Ca * (Ct * N) ^ 2 * JP :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hΦ hCa) hJP
  rw [DifferentialGeometry.Analysis.Spectral.deTurckVectorFieldCovector_backgroundDifference_sub (I := I) (M := M) g g_bg gT gU]
  change covariantJetNormSq (I := I) (M := M) g 2
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Φ P) ≤
    (C * N) ^ 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 1 Φ P) ≤
      Ca * covariantJetNormSq (I := I) (M := M) g 2 Φ * JP := by
        simpa only [JP] using happ Φ P
    _ ≤ Ca * (Ct * N) ^ 2 * JP := hprod
    _ = (C * N) ^ 2 := by
      simp only [mul_pow, hCsq]
      dsimp only [K]
      ring

private theorem deTurckVectorFieldCovariantDerivativeLoweredBase_background_difference_jet_one_lipschitz_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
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
        covariantJetNormSq (I := I) (M := M) g 1
            ((deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
                deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
              (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
                deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g)) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hω⟩ :=
    exists_deTurckVectorFieldCovector_backgroundDifference_pairing_second_order_bound (I := I) (M := M) hDim g g_bg
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  rw [DifferentialGeometry.Analysis.Spectral.deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub (I := I) (M := M) g g_bg gT gU,
    covariantJetNormSq_domDomCongrSection]
  exact (DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_one_covGrad_le_two (I := I) (M := M) g
    ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovector (I := I) (M := M) g gU g))).trans
    (hω T U gT gU hTtie hUtie hTHs hUHs)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covariantJetNormSq_one_cometricRaiseSlot0Field_eq
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0 W) =
      covariantJetNormSq (I := I) (M := M) g 1 W := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq]

theorem exists_deTurckLieInsertionCorrection_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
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
        covariantJetNormSq (I := I) (M := M) g 1
            (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g_bg -
                  deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
                (lieCorrectionZeroInsertion (I := I) (M := M) g gT g_bg -
                  lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
              ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g_bg -
                  deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
                (lieCorrectionZeroInsertion (I := I) (M := M) g gU g_bg -
                  lieCorrectionZeroInsertion (I := I) (M := M) g gU g))) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Ca, hρ, _hCa, hα⟩ :=
    deTurckVectorFieldCovariantDerivativeLoweredBase_background_difference_jet_one_lipschitz_bound (I := I) (M := M) hDim g g_bg
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := 4 * fr * Ca ^ 2
  let C : ℝ := Real.sqrt K
  have hfr : 0 ≤ fr := by positivity
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (mul_nonneg (by norm_num) hfr) (sq_nonneg _)
  have hCsq : C ^ 2 = K := by
    simpa only [C] using Real.sq_sqrt hK
  refine ⟨ρ, C, hρ, Real.sqrt_nonneg _, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let ΛT := deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gT g_bg
  let ΛU := deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gU g_bg
  let AT : SmoothCcTensor g 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g
  let AU : SmoothCcTensor g 0 2 :=
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
      deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g
  let FT : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gT g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gT g)
  let FU : SmoothCcTensor g 2 2 :=
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g_bg -
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
      (lieCorrectionZeroInsertion (I := I) (M := M) g gU g_bg -
        lieCorrectionZeroInsertion (I := I) (M := M) g gU g)
  have hFT : FT = symmetrizedSlotInsertion (I := I) (M := M) g ΛT := by
    simpa only [FT, ΛT] using
      deTurckLieInsertionCorrection_eq_symmetrizedSlotInsertion (I := I) (M := M) g gT g_bg
  have hFU : FU = symmetrizedSlotInsertion (I := I) (M := M) g ΛU := by
    simpa only [FU, ΛU] using
      deTurckLieInsertionCorrection_eq_symmetrizedSlotInsertion (I := I) (M := M) g gU g_bg
  have hFsub : FT - FU =
      symmetrizedSlotInsertion (I := I) (M := M) g (ΛT - ΛU) := by
    rw [hFT, hFU, symmetrizedSlotInsertion_sub]
  have hslot :
      Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU) =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0 (AT - AU) := by
    dsimp only [ΛT, ΛU, AT, AU]
    rw [EndomorphismInsertion.slotInsertEndoCc_sub,
      slotInsertEndoCc_zero_deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gT g_bg,
      slotInsertEndoCc_zero_deTurckInsertionCorrectionEndomorphism (I := I) (M := M) g gU g_bg,
      ← DifferentialGeometry.Analysis.Sobolev.raise_sub]
  have hslotJet : covariantJetNormSq (I := I) (M := M) g 1
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU)) =
        covariantJetNormSq (I := I) (M := M) g 1 (AT - AU) := by
    rw [hslot, covariantJetNormSq_one_cometricRaiseSlot0Field_eq]
  have hA : covariantJetNormSq (I := I) (M := M) g 1 (AT - AU) ≤
      (Ca * N) ^ 2 := by
    simpa only [AT, AU, N] using
      hα T U gT gU hTtie hUtie hTHs hUHs
  change covariantJetNormSq (I := I) (M := M) g 1 (FT - FU) ≤
    (C * N) ^ 2
  rw [hFsub]
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (symmetrizedSlotInsertion (I := I) (M := M) g (ΛT - ΛU)) ≤
      4 * fr * covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 (ΛT - ΛU)) := by
        simpa only [fr] using
          covariantJetNormSq_one_symmetrizedSlotInsertion_le (I := I) (M := M) g (ΛT - ΛU)
    _ = 4 * fr * covariantJetNormSq (I := I) (M := M) g 1 (AT - AU) := by
      rw [hslotJet]
    _ ≤ 4 * fr * (Ca * N) ^ 2 :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num) hfr)
    _ = (C * N) ^ 2 := by
      simp only [mul_pow, hCsq]
      dsimp only [K]
      ring

omit [BoundarylessManifold I M] in
private theorem exists_operatorFieldComposition_covariantJetNormSq_one_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r)
        (A B : ℝ), 0 ≤ A → 0 ≤ B →
        covariantJetNormSq (I := I) (M := M) g 2 Φ ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 1 W ≤ B ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 1
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          (C * A * B) ^ 2 := by
  obtain ⟨K, hK, happ⟩ := DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g p r c
  let C : ℝ := Real.sqrt K
  have hCsq : C ^ 2 = K := by
    simpa only [C] using Real.sq_sqrt hK
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro Φ W A B _hA _hB hΦ hW
  have hW0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 W :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g W
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      K * covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 1 W := happ Φ W
    _ ≤ K * A ^ 2 * covariantJetNormSq (I := I) (M := M) g 1 W :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΦ hK) hW0
    _ ≤ K * A ^ 2 * B ^ 2 :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg hK (sq_nonneg _))
    _ = (C * A * B) ^ 2 := by
      simp only [mul_pow, hCsq]

omit [BoundarylessManifold I M] in
private theorem exists_operatorFieldComposition_difference_covariantJetNormSq_one_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ΦT ΦU : SmoothCcTensor g r c)
        (WT WU : SmoothCcTensor g p r)
        (A DA B DB : ℝ),
        0 ≤ A → 0 ≤ DA → 0 ≤ B → 0 ≤ DB →
        covariantJetNormSq (I := I) (M := M) g 2 ΦU ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (ΦT - ΦU) ≤ DA ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 1 WT ≤ B ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 1 (WT - WU) ≤ DB ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 1
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦT WT -
              OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU WU) ≤
          (C * (A * DB + DA * B)) ^ 2 := by
  obtain ⟨K, hK, happ⟩ := DifferentialGeometry.Analysis.Sobolev.exists_covariantJetNormSq_one_operatorFieldComposition_le (I := I) (M := M) hDim g p r c
  let Q : ℝ := 2 * K
  let C : ℝ := Real.sqrt Q
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num) hK
  have hCsq : C ^ 2 = Q := by
    simpa only [C] using Real.sq_sqrt hQ
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro ΦT ΦU WT WU A DA B DB hA hDA hB hDB
    hΦU hΦD hWT hWD
  have hform :
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦT WT -
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU WU =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU (WT - WU) +
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c (ΦT - ΦU) WT := by
    rw [OperatorField.ccOperatorFieldComp_sub_right, OperatorField.operatorFieldComposition_sub_left]
    module
  have hWD0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 (WT - WU) :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g (WT - WU)
  have hWT0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 WT :=
    Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 1) g WT
  have h0 : K * covariantJetNormSq (I := I) (M := M) g 2 ΦU *
        covariantJetNormSq (I := I) (M := M) g 1 (WT - WU) ≤
      K * A ^ 2 * DB ^ 2 := by
    calc
      _ ≤ K * A ^ 2 * covariantJetNormSq (I := I) (M := M) g 1 (WT - WU) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΦU hK) hWD0
      _ ≤ K * A ^ 2 * DB ^ 2 :=
        mul_le_mul_of_nonneg_left hWD (mul_nonneg hK (sq_nonneg _))
  have h1 : K * covariantJetNormSq (I := I) (M := M) g 2 (ΦT - ΦU) *
        covariantJetNormSq (I := I) (M := M) g 1 WT ≤
      K * DA ^ 2 * B ^ 2 := by
    calc
      _ ≤ K * DA ^ 2 * covariantJetNormSq (I := I) (M := M) g 1 WT :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΦD hK) hWT0
      _ ≤ K * DA ^ 2 * B ^ 2 :=
        mul_le_mul_of_nonneg_left hWT (mul_nonneg hK (sq_nonneg _))
  have hcross : 0 ≤ 2 * (A * DB) * (DA * B) := by positivity
  rw [hform]
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU (WT - WU) +
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c (ΦT - ΦU) WT) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 1
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU (WT - WU)) +
        covariantJetNormSq (I := I) (M := M) g 1
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c (ΦT - ΦU) WT)) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 _ _
    _ ≤ 2 * (K * A ^ 2 * DB ^ 2 + K * DA ^ 2 * B ^ 2) := by
      have hs := add_le_add
        ((happ ΦU (WT - WU)).trans h0)
        ((happ (ΦT - ΦU) WT).trans h1)
      exact mul_le_mul_of_nonneg_left hs (by norm_num)
    _ ≤ 2 * K * (A * DB + DA * B) ^ 2 := by
      nlinarith
    _ = (C * (A * DB + DA * B)) ^ 2 := by
      simp only [mul_pow, hCsq]
      dsimp only [Q]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem ccTensor02SymmCovGrad3_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) (M := M) g (T - U) =
      Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) (M := M) g T -
        Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3 (I := I) (M := M) g U := by
  rw [Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3_def, Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3_def, Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3_def,
    Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub, covGrad_sub]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem koszulCovecCc_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    Tensor.koszulCovecCc (I := I) g (T - U) =
      Tensor.koszulCovecCc (I := I) g T - Tensor.koszulCovecCc (I := I) g U := by
  unfold Tensor.koszulCovecCc
  rw [ccTensor02SymmCovGrad3_sub]
  rw [domDomCongrSection_sub, domDomCongrSection_sub, domDomCongrSection_sub]
  module

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroKappa_self_sub
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
        DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g =
      Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
        (Tensor.koszulCovecCc (I := I) g (T - U)) := by
  rw [kappa_self (I := I) (M := M) g gT T hTtie,
    kappa_self (I := I) (M := M) g gU U hUtie,
    ← domDomCongrSection_sub, ← koszulCovecCc_sub]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covariantJetNormSq_one_lieCorrectionZeroKappa_self_le
    (g : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    covariantJetNormSq (I := I) (M := M) g 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
          (Tensor.koszulCovecCc (I := I) g P)) ≤
      10 * covariantJetNormSq (I := I) (M := M) g 2 P := by
  have hterm : ∀ i ∈ Finset.range 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
          (Tensor.koszulCovecCc (I := I) g P))‖ ^ 2 ≤
        10 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 1) P‖ ^ 2 := by
    intro i _hi
    have hperm :
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
            (Tensor.koszulCovecCc (I := I) g P))‖ ^ 2 =
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
            (Tensor.koszulCovecCc (I := I) g P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun x =>
          Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
            (I := I) (M := M) g (finRotate 3).symm
            (Tensor.koszulCovecCc (I := I) g P) i x)
    rw [hperm]
    exact koszul_l2_succ (I := I) (M := M) g P i
  have hsum := Finset.sum_le_sum hterm
  unfold covariantJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at hsum ⊢
  nlinarith [sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 0 P‖,
    sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P‖,
    sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P‖]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem lieCorrectionZeroKappa_self_difference_covariantJetNormSq_one_le
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    covariantJetNormSq (I := I) (M := M) g 1
        (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
          DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g) ≤
      10 * covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  rw [lieCorrectionZeroKappa_self_sub (I := I) (M := M) g gT gU T U hTtie hUtie]
  exact covariantJetNormSq_one_lieCorrectionZeroKappa_self_le (I := I) (M := M) g (T - U)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem lieCorrectionZeroKappa_self_covariantJetNormSq_one_le
    (g gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gm.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) :
    covariantJetNormSq (I := I) (M := M) g 1
        (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gm g) ≤
      10 * covariantJetNormSq (I := I) (M := M) g 2 P := by
  rw [kappa_self (I := I) (M := M) g gm P htie]
  exact covariantJetNormSq_one_lieCorrectionZeroKappa_self_le (I := I) (M := M) g P

private theorem exists_lieCorrectionZeroPbLow_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : SmoothCcTensor g 0 2) (A : ℝ), 0 ≤ A →
        covariantJetNormSq (I := I) (M := M) g 2 P ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (lieCorrectionZeroPbLow (I := I) (M := M) g P g g_bg) ≤
          (C * A) ^ 2 := by
  obtain ⟨K, hK, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 1 1 2
  let F : SmoothCcTensor g 1 2 :=
    lieFirstOrderFixCd (I := I) (M := M) g g_bg
  let JF : ℝ := covariantJetNormSq (I := I) (M := M) g 2 F
  let Q : ℝ := K * JF
  let C : ℝ := Real.sqrt Q
  have hJF : 0 ≤ JF := by
    dsimp only [JF]
    exact Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact mul_nonneg hK hJF
  have hCsq : C ^ 2 = Q := by
    simpa only [C] using Real.sq_sqrt hQ
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro P A hA hP
  let W : SmoothCcTensor g 1 1 :=
    Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)
  have hWterm : ∀ j ∈ Finset.range 3,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 j W‖ ^ 2 ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2 := by
    intro j _hj
    have hraise :
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 j W‖ ^ 2 =
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)‖ ^ 2 := by
      simpa only [W] using congrArg (fun z : ℝ => z ^ 2)
        (EndomorphismInsertion.norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
          (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P) j)
    rw [hraise]
    have hs := norm_iteratedCovGrad_ccTensor02Symm_le
      (I := I) (M := M) g P j
    nlinarith [norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g P)),
      norm_nonneg (CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P)]
  have hW : covariantJetNormSq (I := I) (M := M) g 2 W ≤ A ^ 2 := by
    unfold covariantJetNormSq
    exact (Finset.sum_le_sum hWterm).trans hP
  have heq : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroPbLow (I := I) (M := M) g P g g_bg) =
        covariantJetNormSq (I := I) (M := M) g 2
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 F W) := by
    unfold covariantJetNormSq
    apply Finset.sum_congr rfl
    intro i _hi
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x => by
        simpa only [F, W] using
          pbLow_riemannianFiberNormSq (I := I) (M := M) g g_bg P i x)
  rw [heq]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 F W) ≤
      K * JF * covariantJetNormSq (I := I) (M := M) g 2 W := by
        simpa only [JF, F] using happ F W
    _ ≤ K * JF * A ^ 2 :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg hK hJF)
    _ = (C * A) ^ 2 := by
      simp only [mul_pow, hCsq]
      dsimp only [Q]

private noncomputable def lieCorrectionZeroKappaBackgroundDifference
    (g gm g_bg : SmoothRiemannianMetric I M) : SmoothCcTensor g 0 3 :=
  DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gm g_bg -
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gm g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem lieCorrectionZeroKappaBackgroundDifference_sub
    (g gT gU g_bg : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gT g_bg -
        lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gU g_bg =
      lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g g_bg := by
  unfold lieCorrectionZeroKappaBackgroundDifference
  rw [kappa_bg (I := I) (M := M) g gT g_bg T hTtie,
    kappa_bg (I := I) (M := M) g gU g_bg U hUtie,
    pbLow_sub (I := I) (M := M) g T U g g_bg]
  module

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroMixedConnectionHalfRF_backgroundDifference
    (g gm g_bg : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) :
    lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g_bg σ -
        lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g σ =
      lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gm g_bg σ := by
  unfold lieCorrectionZeroMixedConnectionHalfExpansion lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion lieCorrectionZeroMixedConnectionBackgroundDifferenceCoefficient
  rw [← OperatorField.ccOperatorFieldComp_sub_right, ← OperatorField.ccOperatorFieldComp_sub_right,
    ← OperatorField.operatorFieldComposition_sub_left, ← Tensor.CovGrad.Permutation.slotExtendIter_sub]

private theorem exists_lieCorrectionZeroKappaBackgroundDifference_covariantJetNormSq_two_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1 →
        covariantJetNormSq (I := I) (M := M) g 2
            (lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gT g_bg) ≤ B ^ 2) ∧
      (∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        covariantJetNormSq (I := I) (M := M) g 2
            (lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gT g_bg -
              lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gU g_bg) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2) := by
  obtain ⟨Kp, hKp, hpb⟩ :=
    exists_lieCorrectionZeroPbLow_covariantJetNormSq_two_bound (I := I) (M := M) hDim g g_bg
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let F : SmoothCcTensor g 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g g_bg
  let F0 : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 F)
  let P0 : ℝ := Kp * Ch
  let B : ℝ := 2 * (F0 + P0)
  let C : ℝ := Kp * Ch
  have hF0 : 0 ≤ F0 := Real.sqrt_nonneg _
  have hF0sq : F0 ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 F := by
    simpa only [F0] using Real.sq_sqrt
      (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g F)
  have hP0 : 0 ≤ P0 := mul_nonneg hKp hCh
  have hB : 0 ≤ B :=
    mul_nonneg (by norm_num) (add_nonneg hF0 hP0)
  have hC : 0 ≤ C := mul_nonneg hKp hCh
  refine ⟨B, C, hB, hC, ?_, ?_⟩
  · intro T gT hTtie hTHs
    let PbT : SmoothCcTensor g 0 3 :=
      lieCorrectionZeroPbLow (I := I) (M := M) g T g g_bg
    have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ch ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 2 T ≤
            (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
              (2 : ℝ) T‖) ^ 2 := by
          simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
        _ ≤ (Ch * 1) ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg hCh (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hTHs hCh) 2
        _ = Ch ^ 2 := by rw [mul_one]
    have hPbT : covariantJetNormSq (I := I) (M := M) g 2 PbT ≤ P0 ^ 2 := by
      simpa only [PbT, P0] using hpb T Ch hCh hT2
    have hkT : lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gT g_bg = F + PbT := by
      unfold lieCorrectionZeroKappaBackgroundDifference
      rw [kappa_bg (I := I) (M := M) g gT g_bg T hTtie]
      dsimp only [F, PbT]
      module
    rw [hkT]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (F + PbT) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 F +
            covariantJetNormSq (I := I) (M := M) g 2 PbT) :=
        Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 F PbT
      _ ≤ 2 * (F0 ^ 2 + P0 ^ 2) := by
        rw [hF0sq]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hPbT) (by norm_num)
      _ ≤ B ^ 2 := by
        dsimp only [B]
        nlinarith [mul_nonneg hF0 hP0]
  · intro T U gT gU hTtie hUtie
    let N : ℝ :=
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    have hN : 0 ≤ N := norm_nonneg _
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
        (Ch * N) ^ 2 := by
      simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
    rw [lieCorrectionZeroKappaBackgroundDifference_sub (I := I) (M := M) g gT gU g_bg T U hTtie hUtie]
    have hp := hpb (T - U) (Ch * N) (mul_nonneg hCh hN) hTU2
    simpa only [C, N, mul_assoc] using hp

private theorem exists_lieCorrectionZeroKappa_self_covariantJetNormSq_bounds
    (g : SmoothRiemannianMetric I M) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      (∀ (T : SmoothCcTensor g 0 2)
        (gT : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1 →
        covariantJetNormSq (I := I) (M := M) g 1
            (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g) ≤ B ^ 2) ∧
      (∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        covariantJetNormSq (I := I) (M := M) g 1
            (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
              DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2) := by
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let B : ℝ := 4 * Ch
  let C : ℝ := 4 * Ch
  have hB : 0 ≤ B := mul_nonneg (by norm_num) hCh
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hCh
  refine ⟨B, C, hB, hC, ?_, ?_⟩
  · intro T gT hTtie hTHs
    have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ch ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 2 T ≤
            (Ch * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
              (2 : ℝ) T‖) ^ 2 := by
          simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
        _ ≤ (Ch * 1) ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg hCh (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hTHs hCh) 2
        _ = Ch ^ 2 := by rw [mul_one]
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g) ≤
        10 * covariantJetNormSq (I := I) (M := M) g 2 T :=
          lieCorrectionZeroKappa_self_covariantJetNormSq_one_le (I := I) (M := M) g gT T hTtie
      _ ≤ 10 * Ch ^ 2 := mul_le_mul_of_nonneg_left hT2 (by norm_num)
      _ ≤ B ^ 2 := by
        dsimp only [B]
        nlinarith [sq_nonneg Ch]
  · intro T U gT gU hTtie hUtie
    let N : ℝ :=
      ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
        (Ch * N) ^ 2 := by
      simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
    calc
      covariantJetNormSq (I := I) (M := M) g 1
          (DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
            DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g) ≤
        10 * covariantJetNormSq (I := I) (M := M) g 2 (T - U) :=
          lieCorrectionZeroKappa_self_difference_covariantJetNormSq_one_le (I := I) (M := M) g gT gU T U hTtie hUtie
      _ ≤ 10 * (Ch * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hTU2 (by norm_num)
      _ ≤ (C * N) ^ 2 := by
        dsimp only [C]
        nlinarith [sq_nonneg (Ch * N)]

private theorem exists_lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion_pairing_first_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (σ : Equiv.Perm (Fin 4))
        (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            (lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gT g_bg σ -
              lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gU g_bg σ) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ2p, Ct2, hρ2p, hCt2, hp2⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρ2b, Bt2, hρ2b, hBt2, hb2⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρ3p, Ct3, hρ3p, hCt3, hp3⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceThree_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρ3b, Bt3, hρ3b, hBt3, hb3⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceThree_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρ4p, Ct4, hρ4p, hCt4, hp4⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceFour_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρ4b, Bt4, hρ4b, hBt4, hb4⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceFour_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨Bk, Ck, hBk, hCk, hkOne, hkPair⟩ :=
    exists_lieCorrectionZeroKappaBackgroundDifference_covariantJetNormSq_two_bounds (I := I) (M := M) hDim g g_bg
  obtain ⟨B0, C0, hB0, hC0, h0One, h0Pair⟩ :=
    exists_lieCorrectionZeroKappa_self_covariantJetNormSq_bounds (I := I) (M := M) g
  obtain ⟨O2, hO2, hone2⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 4 2
  obtain ⟨P2, hP2, hpair2⟩ :=
    exists_operatorFieldComposition_difference_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 4 2
  obtain ⟨O4, hO4, hone4⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 6 4
  obtain ⟨P4, hP4, hpair4⟩ :=
    exists_operatorFieldComposition_difference_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 6 4
  obtain ⟨Ok, hOk, honek⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 3 6
  obtain ⟨Pk, hPk, hpairk⟩ :=
    exists_operatorFieldComposition_difference_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 3 6
  obtain ⟨O3, hO3, hone3⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 5 3
  obtain ⟨P3, hP3, hpair3⟩ :=
    exists_operatorFieldComposition_difference_covariantJetNormSq_one_bound (I := I) (M := M) hDim g 2 5 3
  let sf2 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  let sf3 : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3)
  let A5 : ℝ := sf2 * B0
  let D5 : ℝ := sf2 * C0
  let A4 : ℝ := O3 * Bt3 * A5
  let D4 : ℝ := P3 * (Bt3 * D5 + Ct3 * A5)
  let Ak : ℝ := sf3 * Bk
  let Dk : ℝ := sf3 * Ck
  let A3 : ℝ := Ok * Ak * A4
  let D3 : ℝ := Pk * (Ak * D4 + Dk * A4)
  let A2 : ℝ := O4 * Bt4 * A3
  let D2 : ℝ := P4 * (Bt4 * D3 + Ct4 * A3)
  let A1 : ℝ := O2 * Bt2 * A2
  let D1 : ℝ := P2 * (Bt2 * D2 + Ct2 * A2)
  let ρ : ℝ := min 1
    (min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))))
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    exact lt_min (by norm_num)
      (lt_min hρ2p (lt_min hρ2b
        (lt_min hρ3p (lt_min hρ3b (lt_min hρ4p hρ4b)))))
  have hsf2 : 0 ≤ sf2 := Real.sqrt_nonneg _
  have hsf3 : 0 ≤ sf3 := Real.sqrt_nonneg _
  have hA5 : 0 ≤ A5 := mul_nonneg hsf2 hB0
  have hD5 : 0 ≤ D5 := mul_nonneg hsf2 hC0
  have hA4 : 0 ≤ A4 := mul_nonneg (mul_nonneg hO3 hBt3) hA5
  have hD4 : 0 ≤ D4 := pairing_product_coefficient_nonneg hP3 hBt3 hD5 hCt3 hA5
  have hAk : 0 ≤ Ak := mul_nonneg hsf3 hBk
  have hDk : 0 ≤ Dk := mul_nonneg hsf3 hCk
  have hA3 : 0 ≤ A3 := mul_nonneg (mul_nonneg hOk hAk) hA4
  have hD3 : 0 ≤ D3 := pairing_product_coefficient_nonneg hPk hAk hD4 hDk hA4
  have hA2 : 0 ≤ A2 := mul_nonneg (mul_nonneg hO4 hBt4) hA3
  have hD2 : 0 ≤ D2 := pairing_product_coefficient_nonneg hP4 hBt4 hD3 hCt4 hA3
  have hA1 : 0 ≤ A1 := mul_nonneg (mul_nonneg hO2 hBt2) hA2
  have hD1 : 0 ≤ D1 := pairing_product_coefficient_nonneg hP2 hBt2 hD2 hCt2 hA2
  refine ⟨ρ, D1, hρ, hD1, ?_⟩
  intro σ T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hρ1 : ρ ≤ 1 := by
    dsimp only [ρ]
    exact min_le_left _ _
  have hρ2p' : ρ ≤ ρ2p := by
    dsimp only [ρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ2b' : ρ ≤ ρ2b := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ ρ2b := min_le_left _ _
  have hρ3p' : ρ ≤ ρ3p := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ ρ3p := min_le_left _ _
  have hρ3b' : ρ ≤ ρ3b := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ min ρ3b (min ρ4p ρ4b) := min_le_right _ _
      _ ≤ ρ3b := min_le_left _ _
  have hρ4p' : ρ ≤ ρ4p := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ min ρ3b (min ρ4p ρ4b) := min_le_right _ _
      _ ≤ min ρ4p ρ4b := min_le_right _ _
      _ ≤ ρ4p := min_le_left _ _
  have hρ4b' : ρ ≤ ρ4b := by
    dsimp only [ρ]
    calc
      _ ≤ min ρ2p (min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b)))) :=
        min_le_right _ _
      _ ≤ min ρ2b (min ρ3p (min ρ3b (min ρ4p ρ4b))) := min_le_right _ _
      _ ≤ min ρ3p (min ρ3b (min ρ4p ρ4b)) := min_le_right _ _
      _ ≤ min ρ3b (min ρ4p ρ4b) := min_le_right _ _
      _ ≤ min ρ4p ρ4b := min_le_right _ _
      _ ≤ ρ4b := min_le_right _ _
  have hTHs1 : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ 1 := hTHs.trans hρ1
  have hUHs1 : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ 1 := hUHs.trans hρ1
  have hTHs2p : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ2p := hTHs.trans hρ2p'
  have hUHs2p : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ2p := hUHs.trans hρ2p'
  have hTHs2b : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ2b := hTHs.trans hρ2b'
  have hUHs2b : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ2b := hUHs.trans hρ2b'
  have hTHs3p : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ3p := hTHs.trans hρ3p'
  have hUHs3p : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ3p := hUHs.trans hρ3p'
  have hTHs3b : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ3b := hTHs.trans hρ3b'
  have hUHs3b : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ3b := hUHs.trans hρ3b'
  have hTHs4p : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ4p := hTHs.trans hρ4p'
  have hUHs4p : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ4p := hUHs.trans hρ4p'
  have hTHs4b : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρ4b := hTHs.trans hρ4b'
  have hUHs4b : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρ4b := hUHs.trans hρ4b'
  let Tr2T : SmoothCcTensor g 4 2 :=
    reindexedPureTrace (I := I) (M := M) g gT 2 σ
  let Tr2U : SmoothCcTensor g 4 2 :=
    reindexedPureTrace (I := I) (M := M) g gU 2 σ
  let Tr3T : SmoothCcTensor g 5 3 :=
    reindexedPureTrace (I := I) (M := M) g gT 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let Tr3U : SmoothCcTensor g 5 3 :=
    reindexedPureTrace (I := I) (M := M) g gU 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let Tr4T : SmoothCcTensor g 6 4 :=
    reindexedPureTrace (I := I) (M := M) g gT 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let Tr4U : SmoothCcTensor g 6 4 :=
    reindexedPureTrace (I := I) (M := M) g gU 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let K0T : SmoothCcTensor g 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g
  let K0U : SmoothCcTensor g 0 3 :=
    DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g
  let KbT : SmoothCcTensor g 0 3 :=
    lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gT g_bg
  let KbU : SmoothCcTensor g 0 3 :=
    lieCorrectionZeroKappaBackgroundDifference (I := I) (M := M) g gU g_bg
  let S5T : SmoothCcTensor g 2 5 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 3 2 K0T
  let S5U : SmoothCcTensor g 2 5 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 3 2 K0U
  let E3T : SmoothCcTensor g 3 6 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 3 3 KbT
  let E3U : SmoothCcTensor g 3 6 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 3 3 KbU
  let S4T : SmoothCcTensor g 2 3 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 5 3 Tr3T S5T
  let S4U : SmoothCcTensor g 2 3 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 5 3 Tr3U S5U
  let S3T : SmoothCcTensor g 2 6 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3T S4T
  let S3U : SmoothCcTensor g 2 6 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 6 E3U S4U
  let S2T : SmoothCcTensor g 2 4 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 4 Tr4T S3T
  let S2U : SmoothCcTensor g 2 4 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 4 Tr4U S3U
  let S1T : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Tr2T S2T
  let S1U : SmoothCcTensor g 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 2 Tr2U S2U
  have hTr2T : covariantJetNormSq (I := I) (M := M) g 2 Tr2T ≤ Bt2 ^ 2 := by
    rw [show Tr2T = reindexedPureTrace (I := I) (M := M) g gT 2 σ by rfl,
      covariantJetNormSq_reindexedPureTrace]
    exact hb2 T gT hTtie hTHs2b
  have hTr2U : covariantJetNormSq (I := I) (M := M) g 2 Tr2U ≤ Bt2 ^ 2 := by
    rw [show Tr2U = reindexedPureTrace (I := I) (M := M) g gU 2 σ by rfl,
      covariantJetNormSq_reindexedPureTrace]
    exact hb2 U gU hUtie hUHs2b
  have hTr2D : covariantJetNormSq (I := I) (M := M) g 2 (Tr2T - Tr2U) ≤
      (Ct2 * N) ^ 2 := by
    rw [show Tr2T - Tr2U =
        reindexedPureTrace (I := I) (M := M) g gT 2 σ -
          reindexedPureTrace (I := I) (M := M) g gU 2 σ by rfl,
      reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp2 T U gT gU hTtie hUtie hTHs2p hUHs2p
  have hTr3T : covariantJetNormSq (I := I) (M := M) g 2 Tr3T ≤ Bt3 ^ 2 := by
    rw [show Tr3T = reindexedPureTrace (I := I) (M := M) g gT 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb3 T gT hTtie hTHs3b
  have hTr3U : covariantJetNormSq (I := I) (M := M) g 2 Tr3U ≤ Bt3 ^ 2 := by
    rw [show Tr3U = reindexedPureTrace (I := I) (M := M) g gU 3
        lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb3 U gU hUtie hUHs3b
  have hTr3D : covariantJetNormSq (I := I) (M := M) g 2 (Tr3T - Tr3U) ≤
      (Ct3 * N) ^ 2 := by
    rw [show Tr3T - Tr3U =
        reindexedPureTrace (I := I) (M := M) g gT 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour -
          reindexedPureTrace (I := I) (M := M) g gU 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour by rfl,
      reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp3 T U gT gU hTtie hUtie hTHs3p hUHs3p
  have hTr4T : covariantJetNormSq (I := I) (M := M) g 2 Tr4T ≤ Bt4 ^ 2 := by
    rw [show Tr4T = reindexedPureTrace (I := I) (M := M) g gT 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb4 T gT hTtie hTHs4b
  have hTr4U : covariantJetNormSq (I := I) (M := M) g 2 Tr4U ≤ Bt4 ^ 2 := by
    rw [show Tr4U = reindexedPureTrace (I := I) (M := M) g gU 4
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl, covariantJetNormSq_reindexedPureTrace]
    exact hb4 U gU hUtie hUHs4b
  have hTr4D : covariantJetNormSq (I := I) (M := M) g 2 (Tr4T - Tr4U) ≤
      (Ct4 * N) ^ 2 := by
    rw [show Tr4T - Tr4U =
        reindexedPureTrace (I := I) (M := M) g gT 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne -
          reindexedPureTrace (I := I) (M := M) g gU 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne by rfl,
      reindexedPureTrace_sub, covariantJetNormSq_reindexCoefficientInputSlots]
    simpa only [N] using hp4 T U gT gU hTtie hUtie hTHs4p hUHs4p
  have hK0T : covariantJetNormSq (I := I) (M := M) g 1 K0T ≤ B0 ^ 2 := by
    simpa only [K0T] using h0One T gT hTtie hTHs1
  have hK0D : covariantJetNormSq (I := I) (M := M) g 1 (K0T - K0U) ≤
      (C0 * N) ^ 2 := by
    simpa only [K0T, K0U, N] using h0Pair T U gT gU hTtie hUtie
  have hKbT : covariantJetNormSq (I := I) (M := M) g 2 KbT ≤ Bk ^ 2 := by
    simpa only [KbT] using hkOne T gT hTtie hTHs1
  have hKbU : covariantJetNormSq (I := I) (M := M) g 2 KbU ≤ Bk ^ 2 := by
    simpa only [KbU] using hkOne U gU hUtie hUHs1
  have hKbD : covariantJetNormSq (I := I) (M := M) g 2 (KbT - KbU) ≤
      (Ck * N) ^ 2 := by
    simpa only [KbT, KbU, N] using hkPair T U gT gU hTtie hUtie
  have hS5T : covariantJetNormSq (I := I) (M := M) g 1 S5T ≤ A5 ^ 2 := by
    simpa only [S5T, A5, sf2] using
      RicciLinearization.slotIter_h1b (I := I) (M := M) g 0 3 2 K0T B0 hK0T
  have hS5D : covariantJetNormSq (I := I) (M := M) g 1 (S5T - S5U) ≤
      (D5 * N) ^ 2 := by
    rw [show S5T - S5U =
        Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 3 2 (K0T - K0U) by
      dsimp only [S5T, S5U]
      rw [Tensor.CovGrad.Permutation.slotExtendIter_sub]]
    have hs := RicciLinearization.slotIter_h1b (I := I) (M := M) g 0 3 2
      (K0T - K0U) (C0 * N) hK0D
    simpa only [D5, sf2, mul_assoc] using hs
  have hE3T : covariantJetNormSq (I := I) (M := M) g 2 E3T ≤ Ak ^ 2 := by
    simpa only [E3T, Ak, sf3] using
      RicciLinearization.slotIter_h2b (I := I) (M := M) g 0 3 3 KbT Bk hKbT
  have hE3U : covariantJetNormSq (I := I) (M := M) g 2 E3U ≤ Ak ^ 2 := by
    simpa only [E3U, Ak, sf3] using
      RicciLinearization.slotIter_h2b (I := I) (M := M) g 0 3 3 KbU Bk hKbU
  have hE3D : covariantJetNormSq (I := I) (M := M) g 2 (E3T - E3U) ≤
      (Dk * N) ^ 2 := by
    rw [show E3T - E3U =
        Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 3 3 (KbT - KbU) by
      dsimp only [E3T, E3U]
      rw [Tensor.CovGrad.Permutation.slotExtendIter_sub]]
    have hs := RicciLinearization.slotIter_h2b (I := I) (M := M) g 0 3 3
      (KbT - KbU) (Ck * N) hKbD
    simpa only [Dk, sf3, mul_assoc] using hs
  have hS4T : covariantJetNormSq (I := I) (M := M) g 1 S4T ≤ A4 ^ 2 := by
    simpa only [S4T, A4] using
      hone3 Tr3T S5T Bt3 A5 hBt3 hA5 hTr3T hS5T
  have hS4D : covariantJetNormSq (I := I) (M := M) g 1 (S4T - S4U) ≤
      (D4 * N) ^ 2 := by
    have hp := hpair3 Tr3T Tr3U S5T S5U Bt3 (Ct3 * N) A5 (D5 * N)
      hBt3 (mul_nonneg hCt3 hN) hA5 (mul_nonneg hD5 hN)
      hTr3U hTr3D hS5T hS5D
    have heq : P3 * (Bt3 * (D5 * N) + (Ct3 * N) * A5) = D4 * N := by
      simpa only [D4] using pairing_product_coefficient_mul P3 Bt3 D5 Ct3 A5 N
    rw [← heq]
    simpa only [S4T, S4U] using hp
  have hS3T : covariantJetNormSq (I := I) (M := M) g 1 S3T ≤ A3 ^ 2 := by
    simpa only [S3T, A3] using
      honek E3T S4T Ak A4 hAk hA4 hE3T hS4T
  have hS3D : covariantJetNormSq (I := I) (M := M) g 1 (S3T - S3U) ≤
      (D3 * N) ^ 2 := by
    have hp := hpairk E3T E3U S4T S4U Ak (Dk * N) A4 (D4 * N)
      hAk (mul_nonneg hDk hN) hA4 (mul_nonneg hD4 hN)
      hE3U hE3D hS4T hS4D
    have heq : Pk * (Ak * (D4 * N) + (Dk * N) * A4) = D3 * N := by
      simpa only [D3] using pairing_product_coefficient_mul Pk Ak D4 Dk A4 N
    rw [← heq]
    simpa only [S3T, S3U] using hp
  have hS2T : covariantJetNormSq (I := I) (M := M) g 1 S2T ≤ A2 ^ 2 := by
    simpa only [S2T, A2] using
      hone4 Tr4T S3T Bt4 A3 hBt4 hA3 hTr4T hS3T
  have hS2D : covariantJetNormSq (I := I) (M := M) g 1 (S2T - S2U) ≤
      (D2 * N) ^ 2 := by
    have hp := hpair4 Tr4T Tr4U S3T S3U Bt4 (Ct4 * N) A3 (D3 * N)
      hBt4 (mul_nonneg hCt4 hN) hA3 (mul_nonneg hD3 hN)
      hTr4U hTr4D hS3T hS3D
    have heq : P4 * (Bt4 * (D3 * N) + (Ct4 * N) * A3) = D2 * N := by
      simpa only [D2] using pairing_product_coefficient_mul P4 Bt4 D3 Ct4 A3 N
    rw [← heq]
    simpa only [S2T, S2U] using hp
  have hS1T : covariantJetNormSq (I := I) (M := M) g 1 S1T ≤ A1 ^ 2 := by
    simpa only [S1T, A1] using
      hone2 Tr2T S2T Bt2 A2 hBt2 hA2 hTr2T hS2T
  have hS1D : covariantJetNormSq (I := I) (M := M) g 1 (S1T - S1U) ≤
      (D1 * N) ^ 2 := by
    have hp := hpair2 Tr2T Tr2U S2T S2U Bt2 (Ct2 * N) A2 (D2 * N)
      hBt2 (mul_nonneg hCt2 hN) hA2 (mul_nonneg hD2 hN)
      hTr2U hTr2D hS2T hS2D
    have heq : P2 * (Bt2 * (D2 * N) + (Ct2 * N) * A2) = D1 * N := by
      simpa only [D1] using pairing_product_coefficient_mul P2 Bt2 D2 Ct2 A2 N
    rw [← heq]
    simpa only [S1T, S1U] using hp
  have hhalfT : lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gT g_bg σ = S1T := by
    rfl
  have hhalfU : lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gU g_bg σ = S1U := by
    rfl
  rw [hhalfT, hhalfU]
  simpa only [N] using hS1D

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroMixedConnection_backgroundDifference_eq
    (g gm g_bg : SmoothRiemannianMetric I M) :
    lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g_bg -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gm g =
      (2 : ℝ) •
        (lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gm g_bg Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
          lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gm g_bg
            (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) := by
  rw [lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm g_bg,
    lieCorrectionZeroMixedConnection_eq_expansion (I := I) (M := M) g gm g]
  have h0 := lieCorrectionZeroMixedConnectionHalfRF_backgroundDifference (I := I) (M := M) g gm g_bg Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  have h1 := lieCorrectionZeroMixedConnectionHalfRF_backgroundDifference (I := I) (M := M) g gm g_bg
    (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  simp only [lieCorrectionZeroMixedConnectionExpansion]
  rw [show
      (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g_bg Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g_bg
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) -
        (2 : ℝ) •
          (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne +
            lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g
              (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)) =
        (2 : ℝ) •
          ((lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g_bg Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) +
            (lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g_bg
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
              lieCorrectionZeroMixedConnectionHalfExpansion (I := I) (M := M) g gm g
                (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne))) by module,
    h0, h1]

theorem exists_lieCorrectionZeroMixedConnection_backgroundDifference_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ (T U : SmoothCcTensor g 0 2)
        (gT gU : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) →
        (∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 1
            ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g_bg -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
              (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g_bg -
                lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) ≤
          (C * ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (T - U)‖) ^ 2 := by
  obtain ⟨ρ, Ch, hρ, hCh, hhalf⟩ :=
    exists_lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion_pairing_first_order_bound (I := I) (M := M) hDim g g_bg
  let C : ℝ := 4 * Ch
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hCh
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T U gT gU hTtie hUtie hTHs hUHs
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let D0 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gT g_bg Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne -
      lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gU g_bg Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let D1 : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gT g_bg
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) -
      lieCorrectionZeroMixedConnectionBackgroundDifferenceHalfExpansion (I := I) (M := M) g gU g_bg
        (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  have hD0 : covariantJetNormSq (I := I) (M := M) g 1 D0 ≤ (Ch * N) ^ 2 := by
    simpa only [D0, N] using
      hhalf Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne T U gT gU hTtie hUtie hTHs hUHs
  have hD1 : covariantJetNormSq (I := I) (M := M) g 1 D1 ≤ (Ch * N) ^ 2 := by
    simpa only [D1, N] using
      hhalf (lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) T U gT gU
        hTtie hUtie hTHs hUHs
  have heq :
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g_bg -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g_bg -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g) =
      (2 : ℝ) • (D0 + D1) := by
    rw [lieCorrectionZeroMixedConnection_backgroundDifference_eq (I := I) (M := M) g gT g_bg,
      lieCorrectionZeroMixedConnection_backgroundDifference_eq (I := I) (M := M) g gU g_bg]
    dsimp only [D0, D1]
    module
  have hsum : covariantJetNormSq (I := I) (M := M) g 1 (D0 + D1) ≤
      4 * (Ch * N) ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 1 (D0 + D1) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 1 D0 +
            covariantJetNormSq (I := I) (M := M) g 1 D1) :=
        Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 1 D0 D1
      _ ≤ 2 * ((Ch * N) ^ 2 + (Ch * N) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hD0 hD1) (by norm_num)
      _ = 4 * (Ch * N) ^ 2 := by ring
  rw [heq, Analysis.Sobolev.covariantJetNormSq_smul]
  norm_num
  calc
    4 * covariantJetNormSq (I := I) (M := M) g 1 (D0 + D1) ≤
        4 * (4 * (Ch * N) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (C * N) ^ 2 := by
      dsimp only [C]
      ring

theorem exists_deTurckLieCoefficient_backgroundDifference_pairing_firstOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ : ℝ, ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      0 < ρ ∧
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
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
        ∀ (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      let N := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 1
          (((Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gT gB +
                lieCorrectionZeroField (I := I) (M := M) g gT gB) -
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gT g +
                lieCorrectionZeroField (I := I) (M := M) g gT g)) -
            ((Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gU gB +
                lieCorrectionZeroField (I := I) (M := M) g gU gB) -
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gU g +
                lieCorrectionZeroField (I := I) (M := M) g gU g))) ≤
        (B0 R A * D2 + B1 A * N) ^ 2 := by
  obtain ⟨ρa, Ba0, Ba1, hρa, hBa0, hBa1, hDLa⟩ :=
    exists_deTurckLieConnectionDifferenceDerivCoeffField_background_difference_jet_one_difference_bound (I := I) (M := M) hDim g gB hδ₀0 hδ₀
  obtain ⟨ρb, Cb, hρb, hCb, hDLb⟩ :=
    exists_deTurckLieInsertionCorrection_pairing_firstOrder_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρm, Cm, hρm, hCm, hAMix⟩ :=
    exists_lieCorrectionZeroMixedConnection_backgroundDifference_pairing_firstOrder_bound
      (I := I) (M := M) hDim g gB
  let ρ : ℝ := min ρa (min ρb ρm)
  have hρ : 0 < ρ := lt_min hρa (lt_min hρb hρm)
  obtain ⟨B0, B1, hB0, hB1, hmain⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_deTurckLieCoefficient_background_difference_covariantJetNormSq_one_tame_bound
      (I := I) (M := M) g gB ρ Ba0 Ba1 Cb Cm hBa0 hBa1 hCb hCm
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU
    hTHs hUHs R A D2 hR hA hD2 hU2 hT3 hTU2
  dsimp only
  let N : ℝ :=
    ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let X : SmoothCcTensor g 2 2 :=
    (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)
  let Y : SmoothCcTensor g 2 2 :=
    ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
        (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
          lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
      ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
        (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
          lieCorrectionZeroInsertion (I := I) (M := M) g gU g))
  let Z : SmoothCcTensor g 2 2 :=
    (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
        lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)
  let SX : ℝ := Ba0 R A * D2 + Ba1 A * N
  let SY : ℝ := Cb * N
  let SZ : ℝ := Cm * N
  have hN : 0 ≤ N := norm_nonneg _
  have hSX : 0 ≤ SX := by
    dsimp only [SX]
    exact add_nonneg (mul_nonneg (hBa0 R A) hD2) (mul_nonneg (hBa1 A) hN)
  have hSY : 0 ≤ SY := mul_nonneg hCb hN
  have hSZ : 0 ≤ SZ := mul_nonneg hCm hN
  have hTHsa : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρa := hTHs.trans (min_le_left _ _)
  have hUHsa : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρa := hUHs.trans (min_le_left _ _)
  have hTHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρb :=
    hTHs.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hUHsb : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρb :=
    hUHs.trans (le_trans (min_le_right _ _) (min_le_left _ _))
  have hTHsm : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρm :=
    hTHs.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hUHsm : ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρm :=
    hUHs.trans (le_trans (min_le_right _ _) (min_le_right _ _))
  have hX : covariantJetNormSq (I := I) (M := M) g 1 X ≤ SX ^ 2 := by
    dsimp only [X, SX, N]
    exact hDLa gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU hTHsa hUHsa
      R A D2 hR hA hD2 hU2 hT3 hTU2
  have hY : covariantJetNormSq (I := I) (M := M) g 1 Y ≤ SY ^ 2 := by
    dsimp only [Y, SY, N]
    exact hDLb T U gT gU hTtie hUtie hTHsb hUHsb
  have hZ : covariantJetNormSq (I := I) (M := M) g 1 Z ≤ SZ ^ 2 := by
    dsimp only [Z, SZ, N]
    exact hAMix T U gT gU hTtie hUtie hTHsm hUHsm
  have hsplit :
      ((Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gT gB +
            lieCorrectionZeroField (I := I) (M := M) g gT gB) -
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gT g +
            lieCorrectionZeroField (I := I) (M := M) g gT g)) -
        ((Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gU gB +
            lieCorrectionZeroField (I := I) (M := M) g gU gB) -
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieCoeffField (I := I) (M := M) g gU g +
            lieCorrectionZeroField (I := I) (M := M) g gU g)) =
        (X + Y) + Z := by
    simpa only [X, Y, Z] using
      deTurckLieCoefficient_backgroundDifference_decomposition (I := I) (M := M) g gT gU gB
  exact hmain gT gU T U
    hTHs hUHs R A D2 hR hA hD2 hU2 hT3 hTU2 hsplit hX hY hZ

end DifferentialGeometry.Analysis.Spectral
