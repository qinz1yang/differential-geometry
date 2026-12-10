module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.FirstOrderKernel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.DeTurckLieFirstOrderBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.ConvexJets
public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformCoefficients
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.BackgroundDifferenceFirstDerivativePairingBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation



variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem deTurckLieFirstOrderBackgroundLoweredConnectionDifference_backgroundDifference
    (g gT gB : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT gB -
        deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT g =
      -TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g gB -
        lieCorrectionZeroPbLow (I := I) (M := M) g T g gB := by
  rw [deTurckLieFirstOrderBackgroundLoweredConnectionDifference_eq_neg_lieCorrectionZeroKappa (I := I) (M := M) g gT gB,
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference_eq_neg_lieCorrectionZeroKappa (I := I) (M := M) g gT g,
    kappa_bg (I := I) (M := M) g gT gB T htie]
  module

private noncomputable def deTurckLieFirstOrderBackgroundRaisedConnectionDifference
    (g gT gB : SmoothRiemannianMetric I M) : SmoothCcTensor g 1 2 :=
  Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
      (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT gB))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckLieFirstOrderBackgroundRaisedConnectionDifference_backgroundDifference
    (g gT gB : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
        deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (-TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g gB -
            lieCorrectionZeroPbLow (I := I) (M := M) g T g gB)) := by
  simp only [deTurckLieFirstOrderBackgroundRaisedConnectionDifference]
  rw [← raise_sub, ← domDomCongrSection_sub,
    deTurckLieFirstOrderBackgroundLoweredConnectionDifference_backgroundDifference (I := I) (M := M) g gT gB T htie]


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem deTurckLieFirstOrderBackgroundCoefficientDifference_eq_comp
    (g gT gB : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gT gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
        (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
          deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g)
        (sharpFlatEndoCc (I := I) g gT) := by
  simp only [deTurckLieFirstOrderBackgroundCoefficientDifference, deTurckLieFirstOrderBackgroundRaisedConnectionDifference, deTurckLieFirstOrderBackgroundCoefficient, TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation]
  rw [OperatorField.operatorFieldComposition_sub_left]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckLieFirstOrderBackgroundRaisedConnectionDifference_difference
    (g gT gU gB : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
        deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g) -
      (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU gB -
        deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU g) =
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (-lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g gB)) := by
  rw [deTurckLieFirstOrderBackgroundRaisedConnectionDifference_backgroundDifference (I := I) (M := M) g gT gB T hTtie,
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference_backgroundDifference (I := I) (M := M) g gU gB U hUtie]
  rw [← raise_sub, ← domDomCongrSection_sub]
  congr 2
  rw [pbLow_sub (I := I) (M := M) g T U g gB]
  module

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem deTurckLieFirstOrderBackgroundCoefficientDifference_difference_decomposition
    (g gT gU gB : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gT gB -
        deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gU gB =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
          (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
            deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g)
          (sharpFlatEndoCc (I := I) g gT -
            sharpFlatEndoCc (I := I) g gU) +
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
          ((deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
              deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g) -
            (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU gB -
              deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU g))
          (sharpFlatEndoCc (I := I) g gU) := by
  let AT : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
      deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g
  let AU : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU gB -
      deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU g
  let ST : SmoothCcTensor g 1 1 := sharpFlatEndoCc (I := I) g gT
  let SU : SmoothCcTensor g 1 1 := sharpFlatEndoCc (I := I) g gU
  rw [deTurckLieFirstOrderBackgroundCoefficientDifference_eq_comp (I := I) (M := M) g gT gB,
    deTurckLieFirstOrderBackgroundCoefficientDifference_eq_comp (I := I) (M := M) g gU gB]
  change OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT ST -
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AU SU =
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT (ST - SU) +
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (AT - AU) SU
  have hR : OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT (ST - SU) =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT ST -
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT SU := by
    rw [OperatorField.ccOperatorFieldComp_sub_right]
  have hL : OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (AT - AU) SU =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT SU -
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AU SU := by
    rw [OperatorField.operatorFieldComposition_sub_left]
  rw [hR, hL]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem covariantJetNormSq_two_neg_lieCorrectionZeroKappa_base_eq
    (g gB : SmoothRiemannianMetric I M) :
    covariantJetNormSq (I := I) (M := M) g 2
        (-TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g gB) =
      covariantJetNormSq (I := I) (M := M) g 2
        (ConnectionDifference.connectionDifferenceSection (I := I) gB g) := by
  rw [kappa_base_neg (I := I) (M := M) g gB]
  simp only [neg_neg]
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro i _
  rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g 0 (3 + i),
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
      (I := I) (M := M) g 1 (2 + i)]
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g gB i x)

private theorem exists_deTurckLieFirstOrderBackgroundRaisedConnectionDifference_pairing_second_order_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ L D : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 ≤ D ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v),
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
            deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g) ≤ L ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
              deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g) -
            (deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU gB -
              deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU g)) ≤
          (D * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) (T - U)‖) ^ 2 := by
  obtain ⟨Kp, hKp, hpb⟩ :=
    RicciLinearization.pbLow_h2_mul (I := I) (M := M) hDim g gB
  obtain ⟨Ch, hCh, hhs⟩ :=
    hs2_low2 (I := I) (M := M) g 2
  let F : SmoothCcTensor g 0 3 :=
    -TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g gB
  let F0 : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 F)
  let D : ℝ := Kp * Ch
  let L : ℝ := 2 * (F0 + D)
  have hF0 : 0 ≤ F0 := Real.sqrt_nonneg _
  have hF0sq : F0 ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 F := by
    simpa only [F0] using Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD : 0 ≤ D := mul_nonneg hKp hCh
  have hL : 0 ≤ L :=
    mul_nonneg (by norm_num) (add_nonneg hF0 hD)
  refine ⟨1, L, D, by norm_num, hL, hD, ?_⟩
  intro gT gU T U hTtie hUtie hTHs
  let N : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let LT : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT gB -
      deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gT g
  let LU : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU gB -
      deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gU g
  let PbT : SmoothCcTensor g 0 3 :=
    lieCorrectionZeroPbLow (I := I) (M := M) g T g gB
  have hN : 0 ≤ N := norm_nonneg _
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ Ch ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 T ≤
          (Ch * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) T‖) ^ 2 := by
        simpa only [covariantJetNormSq, Nat.reduceAdd] using hhs T
      _ ≤ (Ch * 1) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg hCh (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hTHs hCh) 2
      _ = Ch ^ 2 := by rw [mul_one]
  have hTU2 : covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤
      (Ch * N) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, N] using hhs (T - U)
  have hPbT : covariantJetNormSq (I := I) (M := M) g 2 PbT ≤ D ^ 2 := by
    simpa only [PbT, D] using hpb T Ch hCh hT2
  have hLT : covariantJetNormSq (I := I) (M := M) g 2 LT ≤ L ^ 2 := by
    rw [show LT =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (F - PbT)) by
      simpa only [LT, F, PbT] using
        deTurckLieFirstOrderBackgroundRaisedConnectionDifference_backgroundDifference (I := I) (M := M) g gT gB T hTtie]
    rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
        TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (F - PbT)]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (F - PbT) =
          covariantJetNormSq (I := I) (M := M) g 2 (F + -PbT) := by
        rw [sub_eq_add_neg]
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 F +
          covariantJetNormSq (I := I) (M := M) g 2 (-PbT)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 F (-PbT)
      _ = 2 * (F0 ^ 2 + covariantJetNormSq (I := I) (M := M) g 2 PbT) := by
        rw [covariantJetNormSq_neg (I := I) (M := M) g 2 PbT, hF0sq]
      _ ≤ 2 * (F0 ^ 2 + D ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hPbT) (by norm_num)
      _ ≤ L ^ 2 := by
        simpa only [L, mul_one] using
          two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hF0 hD zero_le_one
  have hPbD : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g gB) ≤
      (D * N) ^ 2 := by
    simpa only [D, mul_assoc] using hpb (T - U) (Ch * N)
      (mul_nonneg hCh hN) hTU2
  have hLD : covariantJetNormSq (I := I) (M := M) g 2 (LT - LU) ≤
      (D * N) ^ 2 := by
    rw [show LT - LU =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (-lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g gB)) by
      simpa only [LT, LU] using
        deTurckLieFirstOrderBackgroundRaisedConnectionDifference_difference (I := I) (M := M) g gT gU gB T U hTtie hUtie]
    rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
        TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation,
      covariantJetNormSq_neg (I := I) (M := M) g 2]
    exact hPbD
  simpa only [LT, LU, N] using And.intro hLT hLD

private theorem exists_sharpFlatEndoCc_pairing_second_order_bounds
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
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
      covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT) ≤ S ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gU) ≤ S ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          (sharpFlatEndoCc (I := I) g gT -
            sharpFlatEndoCc (I := I) g gU) ≤
          (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
            (2 : ℝ) (T - U)‖) ^ 2  := by
  exact DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.exists_sharpFlatEndoCc_pairing_second_order_bounds
    (I := I) (M := M) hDim g hδ₀0 hδ₀






theorem exists_deTurckLieFirstOrderCoefficient_backgroundDifference_covariantJetNormSq_two_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 2 g gBase Λ →
        MetricCovDerivOrderBoundOn (I := I) Set.univ 3 g gBase Λ →
        ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
          (∀ (x : M) (u v : TangentSpace I x),
            gm.inner x u v = g.inner x u v +
              ccTensorBilinSymm (I := I) g P x u v) →
          ∀ {δ : ℝ}, δ ≤ δ₀ → 0 ≤ δ →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) δ →
          ∀ R : ℝ, 0 ≤ R →
          covariantJetNormSq (I := I) (M := M) g 2 P ≤ R ^ 2 →
          covariantJetNormSq (I := I) (M := M) g 2
            (RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gm gBase -
              RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gm g) ≤
            (B R) ^ 2 := by
  have hΛ0 : 0 ≤ Λ := le_trans (by norm_num) hΛ
  obtain ⟨Bt, hBt, htrace⟩ :=
    exists_uniform_deTurckLieTraceTwo_h2_bound (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨Bs, hBs, hsharp⟩ :=
    exists_uniform_metricSharpDifference_h2_bound (I := I) (M := M) hDim gBase hΛ0 hδ₀
  obtain ⟨Fm, hFm, hfix⟩ :=
    exists_uniform_lieFirstOrderFixCd_jet_two_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Fc, hFc, hconn⟩ :=
    exists_uniform_connectionDifferenceSection_jet_two_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Bp, hBp, hpb⟩ :=
    pbLow_h2_uniform (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Ca, hCa, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 1 1 2
  obtain ⟨Cp, hCp, hpiece⟩ :=
    exists_uniform_deTurckLieTraceCoeffPiece_jet_two_bound (I := I) (M := M) hDim gBase hΛ
  let S : ℝ := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 2)
  let L : ℝ → ℝ := fun R => 2 * (Fc + Bp R)
  let Ppsi : ℝ → ℝ := fun R => Ca * L R * Bs R
  let Qfix : ℝ → ℝ := fun R => Cp * Bt R * (S * Fm)
  let Qpsi : ℝ → ℝ := fun R => Cp * Bt R * (S * Ppsi R)
  let B : ℝ → ℝ := fun R => 2 * (Qfix R + Qpsi R + Qpsi R)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hL : ∀ R : ℝ, 0 ≤ R → 0 ≤ L R := by
    intro R hR
    exact mul_nonneg (by norm_num) (add_nonneg hFc (hBp R hR))
  have hPpsi : ∀ R : ℝ, 0 ≤ R → 0 ≤ Ppsi R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCa (hL R hR)) (hBs R hR)
  have hQfix : ∀ R : ℝ, 0 ≤ R → 0 ≤ Qfix R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCp (hBt R hR)) (mul_nonneg hS hFm)
  have hQpsi : ∀ R : ℝ, 0 ≤ R → 0 ≤ Qpsi R := by
    intro R hR
    exact mul_nonneg (mul_nonneg hCp (hBt R hR))
      (mul_nonneg hS (hPpsi R hR))
  refine ⟨B, fun R hR =>
    mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hQfix R hR) (hQpsi R hR))
        (hQpsi R hR)), ?_⟩
  intro g hEq hjet1 hjet2 hjet3 gm P htie δ hδ_le hδ_nonneg hbound
    R hR hP
  let Fix : SmoothCcTensor g 1 2 :=
    lieFirstOrderFixCd (I := I) (M := M) g gBase
  let CovFix : SmoothCcTensor g 0 3 :=
    -TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g gBase
  let Pb : SmoothCcTensor g 0 3 :=
    lieCorrectionZeroPbLow (I := I) (M := M) g P g gBase
  let Left : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gm gBase -
      deTurckLieFirstOrderBackgroundRaisedConnectionDifference (I := I) (M := M) g gm g
  let Sharp : SmoothCcTensor g 1 1 :=
    sharpFlatEndoCc (I := I) g gm
  let Psi : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gm gBase
  have hTrace : ∀ σ : Equiv.Perm (Fin 4),
      covariantJetNormSq (I := I) (M := M) g 2
          (RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff (I := I) (M := M) g gm σ) ≤
        (Bt R) ^ 2 := by
    intro σ
    rw [RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieTraceCoeff_eq_reindexCoefficientInputSlots_pureTrace (I := I) (M := M) g gm σ]
    exact htrace g hEq hjet1 hjet2 gm P htie hδ_le hδ_nonneg hbound σ R hR hP
  have hSharp : covariantJetNormSq (I := I) (M := M) g 2 Sharp ≤
      (Bs R) ^ 2 := by
    exact hsharp g hEq hjet1 hjet2 gm P htie hδ_le hδ_nonneg hbound R hR hP
  have hFix : covariantJetNormSq (I := I) (M := M) g 2 Fix ≤ Fm ^ 2 := by
    exact hfix g hEq hjet1 hjet2 hjet3
  have hCovFix : covariantJetNormSq (I := I) (M := M) g 2 CovFix ≤ Fc ^ 2 := by
    rw [show covariantJetNormSq (I := I) (M := M) g 2 CovFix =
        covariantJetNormSq (I := I) (M := M) g 2
          (ConnectionDifference.connectionDifferenceSection (I := I) gBase g) by
      exact covariantJetNormSq_two_neg_lieCorrectionZeroKappa_base_eq (I := I) (M := M) g gBase]
    exact hconn g hEq hjet1 hjet2 hjet3
  have hPb : covariantJetNormSq (I := I) (M := M) g 2 Pb ≤ (Bp R) ^ 2 := by
    exact hpb g hEq hjet1 hjet2 hjet3 P R hR hP
  have hLeft : covariantJetNormSq (I := I) (M := M) g 2 Left ≤
      (L R) ^ 2 := by
    rw [show Left =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (CovFix - Pb)) by
      exact deTurckLieFirstOrderBackgroundRaisedConnectionDifference_backgroundDifference (I := I) (M := M) g gm gBase P htie]
    rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
        TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (CovFix - Pb)]
    calc
      covariantJetNormSq (I := I) (M := M) g 2 (CovFix - Pb) =
          covariantJetNormSq (I := I) (M := M) g 2 (CovFix + -Pb) := by
        rw [sub_eq_add_neg]
      _ ≤ 2 * (covariantJetNormSq (I := I) (M := M) g 2 CovFix +
          covariantJetNormSq (I := I) (M := M) g 2 (-Pb)) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 CovFix (-Pb)
      _ = 2 * (covariantJetNormSq (I := I) (M := M) g 2 CovFix +
          covariantJetNormSq (I := I) (M := M) g 2 Pb) := by
        rw [covariantJetNormSq_neg (I := I) (M := M) g 2 Pb]
      _ ≤ 2 * (Fc ^ 2 + (Bp R) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hCovFix hPb) (by norm_num)
      _ ≤ (L R) ^ 2 := by
        simpa only [L, mul_one] using
          two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hFc (hBp R hR) zero_le_one
  have hPsi : covariantJetNormSq (I := I) (M := M) g 2 Psi ≤
      (Ppsi R) ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gm gBase) ≤ (Ppsi R) ^ 2
    rw [deTurckLieFirstOrderBackgroundCoefficientDifference_eq_comp (I := I) (M := M) g gm gBase]
    exact happ g hEq hjet1 hjet2 Left Sharp (L R) (Bs R)
        (hL R hR) (hBs R hR)
        hLeft hSharp
  let V0 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gm TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
      TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation Fix
  let V1 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gm lieFirstOrderSigmaA
      (Equiv.refl (Fin 3)) Psi
  let V2 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gm lieFirstOrderSigmaASwap
      (Equiv.refl (Fin 3)) Psi
  have hV0 : covariantJetNormSq (I := I) (M := M) g 2 V0 ≤ (Qfix R) ^ 2 := by
    exact hpiece g hEq hjet1 hjet2 gm TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation Fix
        (Bt R) Fm (hBt R hR) hFm
        (hTrace TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks) hFix
  have hV1 : covariantJetNormSq (I := I) (M := M) g 2 V1 ≤ (Qpsi R) ^ 2 := by
    exact hpiece g hEq hjet1 hjet2 gm lieFirstOrderSigmaA (Equiv.refl (Fin 3)) Psi
        (Bt R) (Ppsi R) (hBt R hR) (hPpsi R hR)
        (hTrace lieFirstOrderSigmaA) hPsi
  have hV2 : covariantJetNormSq (I := I) (M := M) g 2 V2 ≤ (Qpsi R) ^ 2 := by
    exact hpiece g hEq hjet1 hjet2 gm lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) Psi (Bt R) (Ppsi R)
        (hBt R hR) (hPpsi R hR)
        (hTrace lieFirstOrderSigmaASwap) hPsi
  have hcorr :
      RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gm gBase -
          RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gm g =
        V0 + V1 + V2 := by
    exact deTurckLieFirstOrderCoefficient_backgroundDifference_decomposition (I := I) (M := M) g gm gBase
  rw [hcorr]
  change covariantJetNormSq (I := I) (M := M) g 2 (V0 + V1 + V2) ≤ (B R) ^ 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (V0 + V1 + V2) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 (V0 + V1) +
          covariantJetNormSq (I := I) (M := M) g 2 V2) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 (V0 + V1) V2
    _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 V0 +
          covariantJetNormSq (I := I) (M := M) g 2 V1) +
        covariantJetNormSq (I := I) (M := M) g 2 V2) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (covariantJetNormSq_add_le (I := I) (M := M) g 2 V0 V1) le_rfl)
        (by norm_num)
    _ ≤ 2 * (2 * ((Qfix R) ^ 2 + (Qpsi R) ^ 2) +
        (Qpsi R) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hV0 hV1) (by norm_num))
          hV2) (by norm_num)
    _ ≤ (2 * (Qfix R + Qpsi R + Qpsi R)) ^ 2 :=
      two_mul_two_sq_add_sq_add_sq_le_four_sum_sq
        (Qfix R) (Qpsi R) (hQfix R hR) (hQpsi R hR)
    _ = (B R) ^ 2 := rfl

noncomputable def lowerScaleFirstOrderCoefficientBackgroundDifference
    (g gBase : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 3 2 :=
  (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ_lt hδT hδZ).firstOrderCoefficient -
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g T hδ_lt hδT hδZ).firstOrderCoefficient

private noncomputable def lowerScaleFirstOrderCoefficient_backgroundDifferencePathIntegral
    (g gBase : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    SmoothCcTensor g 3 2 :=
  Tensor.CovGrad.Parametric.pathIntegralCoeffField (I := I) (M := M) g 3 2
    (fun s =>
      ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s)
    (metricPerturbationPathDomain (δ := δ) (δ' := δ))
    metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt)
    (by
      change RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 3
        (fun s =>
          ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
              g gBase T 0 hδT hδZ s -
            ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
              g g T 0 hδT hδZ s)
      exact RicciLinearization.CovariantJetDecomposition.covariantJetJoint_sub (I := I) (M := M) g _ _
        (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M)
          g gBase T 0 hδT hδZ)
        (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M)
          g g T 0 hδT hδZ))

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lowerScaleFirstOrderCoefficient_backgroundDifferencePathIntegral_toModel
    (g gBase : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ) (x : M) :
    TensorRSSpace.toModel
        ((lowerScaleFirstOrderCoefficient_backgroundDifferencePathIntegral
          (I := I) (M := M) g gBase T hδ_lt hδT hδZ).toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
            g gBase T 0 hδT hδZ s -
          ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
            g g T 0 hδT hδZ s).toSection x) := by
  unfold lowerScaleFirstOrderCoefficient_backgroundDifferencePathIntegral
  exact Tensor.CovGrad.Parametric.pathIntegralCoeffField_toModel (I := I) (M := M) g 3 2 _ _ _ _ _ x

private theorem lowerScaleFirstOrderCoefficient_backgroundDifference_eq_pathIntegral
    (g gBase : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    lowerScaleFirstOrderCoefficientBackgroundDifference (I := I) (M := M) g gBase T hδ_lt hδT hδZ =
      lowerScaleFirstOrderCoefficient_backgroundDifferencePathIntegral (I := I) (M := M) g gBase T hδ_lt hδT hδZ := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  have hsub : ∀ a b : TensorRSSpace 3 2 I x,
      TensorRSSpace.toModel (a - b) =
        TensorRSSpace.toModel a - TensorRSSpace.toModel b :=
    fun a b => (tensorRSSpaceContinuousLinearEquiv (I := I) 3 2 x).map_sub a b
  apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆
      metricPerturbationPathDomain (δ := δ) (δ' := δ) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hBcont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 3 2
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase
        T 0 hδT hδZ s)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gBase T 0 hδT hδZ) x
  have hScont :=
    jointContMDiff_toModel_continuous_slice
      (I := I) g 3 2
      (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g
        T 0 hδT hδZ s)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ))
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g T 0 hδT hδZ) x
  have hBint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase
          T 0 hδT hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hBcont.mono hSI).intervalIntegrable
  have hSint : IntervalIntegrable
      (fun s : ℝ => TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g
          T 0 hδT hδZ s).toSection x))
      MeasureTheory.volume 0 1 :=
    (hScont.mono hSI).intervalIntegrable
  simp only [lowerScaleFirstOrderCoefficientBackgroundDifference, DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    hsub]
  rw [Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderFirstOrderPathIntegral_toModel,
    Intrinsic.DeTurckCoefficients.RHS.ricciDeTurckRemainderFirstOrderPathIntegral_toModel]
  rw [lowerScaleFirstOrderCoefficient_backgroundDifferencePathIntegral_toModel]
  simp only [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    hsub]
  rw [intervalIntegral.integral_sub hBint hSint]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem rhsLow1Coeff_backgroundDifference_eq_deTurckLieFirstOrderCoefficientDifference
    (g gBase : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase T 0 hδT hδZ s -
        ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s =
      RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) gBase -
        RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδT hδZ s) g := by
  simp only [ricciDeTurckRemainderFirstOrderCoefficient]
  abel

theorem exists_lowerScaleFirstOrderCoefficient_backgroundDifference_covariantJetNormSq_two_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T : SmoothCcTensor g 0 2) {δ : ℝ},
          (hδ_le : δ ≤ δ₀) → 0 ≤ δ →
          (hδT : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ) →
          (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ) →
          ∀ R : ℝ, 0 ≤ R →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
          covariantJetNormSq (I := I) (M := M) g 2
            (lowerScaleFirstOrderCoefficientBackgroundDifference (I := I) (M := M) g gBase T
              (lt_of_le_of_lt hδ_le hδ₀) hδT hδZ) ≤
            (B R) ^ 2 := by
  obtain ⟨C, hC⟩ := exists_convex_jets (I := I) (M := M) gBase hΛ
  obtain ⟨Bc, hBc, hcorr⟩ :=
    exists_deTurckLieFirstOrderCoefficient_backgroundDifference_covariantJetNormSq_two_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀
  let B : ℝ → ℝ := fun R => Bc (C.secondOrder * R)
  have hB : ∀ R : ℝ, 0 ≤ R → 0 ≤ B R := by
    intro R hR
    exact hBc (C.secondOrder * R) (mul_nonneg hC.secondOrder_nonneg hR)
  refine ⟨B, hB, ?_⟩
  intro g hEq hjet T δ hδ_le hδ_nonneg hδT hδZ R hR hTHs
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  rw [lowerScaleFirstOrderCoefficient_backgroundDifference_eq_pathIntegral (I := I) (M := M) g gBase T hδ_lt hδT hδZ]
  let Φ : ℝ → SmoothCcTensor g 3 2 := fun s =>
    ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g gBase T 0 hδT hδZ s -
      ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g g T 0 hδT hδZ s
  let S : Set ℝ := metricPerturbationPathDomain (δ := δ) (δ' := δ)
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ S := by
    dsimp only [S]
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt
  have hjoint :
      RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g 3 Φ
        (δ := δ) (δ' := δ) := by
    dsimp only [Φ]
    exact RicciLinearization.CovariantJetDecomposition.covariantJetJoint_sub (I := I) (M := M) g _ _
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g gBase T 0 hδT hδZ)
      (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g g T 0 hδT hδZ)
  obtain ⟨hpath2, _hpath3⟩ := hC.bounds g hEq hjet
  have hZero : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ R := by
    have hz := TensorHilbert.CovariantJet.ccTensorToHs_smul (I := I) (M := M) g 2 (2 : ℝ) 0
      (0 : SmoothCcTensor g 0 2)
    have hz' : TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2) = 0 := by
      simpa only [zero_smul] using hz
    rw [hz', norm_zero]
    exact hR
  have hCR : 0 ≤ C.secondOrder * R := mul_nonneg hC.secondOrder_nonneg hR
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      covariantJetNormSq (I := I) (M := M) g 2 (Φ s) ≤ (B R) ^ 2 := by
    intro s hs
    let P : SmoothCcTensor g 0 2 :=
      convexPerturbation (I := I) g T 0 s
    let gm : SmoothRiemannianMetric I M :=
      metricPerturbationPath (I := I) g T 0 hδT hδZ s
    have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    have hPtie : ∀ (x : M) (u v : TangentSpace I x),
        gm.inner x u v = g.inner x u v +
          ccTensorBilinSymm (I := I) g P x u v := by
      intro x u v
      exact metricPerturbationPath_inner_of_mem (I := I) g T 0 hδT hδZ hs_mem x u v
    have hδP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
        (ccTensorBilinSymm (I := I) g P) δ := by
      intro x u v
      have hraw := convexPerturbation_gFibreOpBound_abs
        (I := I) g T 0 hδT hδZ s x u v
      have heq : |1 - s| * δ + |s| * δ = δ := by
        rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s),
          abs_of_nonneg hs.1]
        ring
      simpa only [P, convexPerturbation, smul_zero, zero_add, heq] using hraw
    have hP2 : covariantJetNormSq (I := I) (M := M) g 2 P ≤
        (C.secondOrder * R) ^ 2 := by
      exact hpath2 T 0 R hR hTHs hZero s hs
    have hraw := hcorr g hEq (hjet 1 (by norm_num))
      (hjet 2 (by norm_num)) (hjet 3 (by norm_num)) gm P hPtie
      hδ_le hδ_nonneg hδP (C.secondOrder * R) hCR hP2
    rw [show Φ s =
        RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gm gBase -
          RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g gm g by
      dsimp only [Φ, gm]
      exact rhsLow1Coeff_backgroundDifference_eq_deTurckLieFirstOrderCoefficientDifference (I := I) (M := M) g gBase T hδT hδZ s]
    exact hraw
  have hpath := Tensor.CovGrad.Parametric.path_jetL2_le (I := I) (M := M) g 3 2 2
    Φ S metricPerturbationPathDomain_isOpen hSI hjoint
    (B := B R) hpoint
  exact hpath



end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing
