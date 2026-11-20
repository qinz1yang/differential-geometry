module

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

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricRaiseSlot0Field_add_at_zero
    (g : SmoothRiemannianMetric I M)
    (W W' : SmoothCcTensor g 0 2) :
    cometricRaiseSlot0Field (I := I) (M := M) g 0 (W + W') =
      cometricRaiseSlot0Field (I := I) (M := M) g 0 W +
        cometricRaiseSlot0Field (I := I) (M := M) g 0 W' := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [SmoothCcTensor.toSection_add,
    cometricRaiseSlot0Field_toSection]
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
      ccOperatorFieldComp (I := I) (M := M) g 0 3 1
        (reindexedPureTrace (I := I) (M := M) g gT 1 (Equiv.refl _) -
          reindexedPureTrace (I := I) (M := M) g gU 1 (Equiv.refl _))
        (metricLoweredConnectionDifferenceCoefficient (I := I) g g -
          metricLoweredConnectionDifferenceCoefficient (I := I) g g_bg) := by
  rw [deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gT g_bg g,
    deTurckVectorFieldCovector_sub_eq_reindexedPureTrace_ccOperatorFieldComp (I := I) (M := M) g gU g_bg g]
  rw [operatorFieldComposition_sub_left]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_sub
    (g g_bg gT gU : SmoothRiemannianMetric I M) :
    (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gT g) -
      (deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gU g) =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g 0 1
          ((deTurckVectorFieldCovector (I := I) (M := M) g gT g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gT g) -
            (deTurckVectorFieldCovector (I := I) (M := M) g gU g_bg -
              deTurckVectorFieldCovector (I := I) (M := M) g gU g))) := by
  rw [DifferentialGeometry.Integral.Connection.deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq (I := I) (M := M) g g_bg gT,
    DifferentialGeometry.Integral.Connection.deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq (I := I) (M := M) g g_bg gU,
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
        (slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gT g) -
          slotInsertEndoCc (I := I) (M := M) g 3
            (metricComparisonEndomorphismField (I := I) (M := M) gU g)) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
  have hsymm : ccTensor02Symm (I := I) (M := M) g (T - U) = T - U := by
    have hTs := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensor02Symm_eq_self (I := I) (M := M) g T hT
    have hUs := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensor02Symm_eq_self (I := I) (M := M) g U hU
    change ccTensor02Symm (I := I) (M := M) g T = T at hTs
    change ccTensor02Symm (I := I) (M := M) g U = U at hUs
    change ccTensor02Symm (I := I) (M := M) g (T - U) = T - U
    rw [ccTensor02Symm_sub, hTs, hUs]
  rw [← slotInsertEndoCc_sub,
    DifferentialGeometry.Analysis.Spectral.reverseMetricSlot_sub (I := I) (M := M)
      g gT gU T U hTtie hUtie]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (slotInsertEndoCc (I := I) (M := M) g 3
          (symmRaiseEndo (I := I) (M := M) g (T - U))) ≤
      (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2
          (slotInsertEndoCc (I := I) (M := M) g 0
            (symmRaiseEndo (I := I) (M := M) g (T - U))) :=
      covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g 3 2
        (symmRaiseEndo (I := I) (M := M) g (T - U))
    _ = (Module.finrank ℝ E : ℝ) ^ 3 *
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) := by
      rw [insert_symmRaise_eq, covariantJetNormSq_cometricRaiseSlot0Field,
        covariantJetNormSq_domDomCongrSection, hsymm]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCoefficient_backgroundDifference_decomposition
    (g gT gU gB : SmoothRiemannianMetric I M) :
    ((deTurckLieCoeffField (I := I) (M := M) g gT gB +
          lieCorrectionZeroField (I := I) (M := M) g gT gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gT g +
          lieCorrectionZeroField (I := I) (M := M) g gT g)) -
      ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
          lieCorrectionZeroField (I := I) (M := M) g gU gB) -
        (deTurckLieCoeffField (I := I) (M := M) g gU g +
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

end DifferentialGeometry.Analysis.Spectral
