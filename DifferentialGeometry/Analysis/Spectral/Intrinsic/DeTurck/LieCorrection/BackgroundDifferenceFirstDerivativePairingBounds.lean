module

public import DifferentialGeometry.Analysis.Estimates.ProductBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.FirstOrderKernel
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound.PieceL2JetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.TracePiecePairing
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.SecondOrderCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.KernelRadiusFreeBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PairTrace
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformCoefficients
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.LowOrderKappaBounds
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability

@[expose] public section
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
theorem exists_deTurckLieFirstOrderBackgroundCoefficient_difference_pairing_secondOrder_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ P B : ℝ,
      0 < ρ ∧ 0 ≤ P ∧ 0 ≤ B ∧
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
      let N := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT gB -
            deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g) ≤ P ^ 2 ∧
        covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT gB -
              deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g) -
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gU gB -
              deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gU g)) ≤
          (B * N) ^ 2 := by
  have htwo (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        2 * (x ^ 2 + y ^ 2) ≤ (2 * (x + y)) ^ 2 := by
      nlinarith only [sq_nonneg x, sq_nonneg y, mul_nonneg hx hy]
  let raised : ∀ (g gT gB : SmoothRiemannianMetric I M), SmoothCcTensor g 1 2 :=
      fun g gT gB =>
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT gB))
  let coeffDiff : ∀ (g gT gB : SmoothRiemannianMetric I M), SmoothCcTensor g 1 2 :=
      fun g gT gB =>
        deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT gB -
          deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g
  have hCometric
      (g : SmoothRiemannianMetric I M) (s : ℕ)
      (A B : SmoothCcTensor g 0 (s + 2)) :
      Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s (A - B) =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s A -
          Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s B := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rw [show
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s A -
          Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s B).toSection x =
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s A).toSection x -
          (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s B).toSection x from by
      rw [SmoothCcTensor.toSection_sub]
      rfl]
    rw [Tensor.cometricRaiseSlot0Field_toSection,
      Tensor.cometricRaiseSlot0Field_toSection,
      Tensor.cometricRaiseSlot0Field_toSection]
    rw [show
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          (A - B).toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          A.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          B.toSection x) (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) from by
      rw [SmoothCcTensor.toSection_sub]
      rfl]
    exact ContinuousLinearMap.map_sub _ _ _
  have hLowerBgDiff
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
  have hRaisedBgDiff
      (g gT gB : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g 0 2)
      (htie : ∀ (x : M) (u v : TangentSpace I x),
        gT.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g T x u v) :
      raised g gT gB -
          raised g gT g =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (-TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g g gB -
              lieCorrectionZeroPbLow (I := I) (M := M) g T g gB)) := by
    simp only [raised]
    rw [← hCometric, ← domDomCongrSection_sub,
      hLowerBgDiff g gT gB T htie]
  have hCoeffEqComp
      (g gT gB : SmoothRiemannianMetric I M) :
      coeffDiff g gT gB =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
          (raised g gT gB -
            raised g gT g)
          (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT) := by
    simp only [coeffDiff, raised, deTurckLieFirstOrderBackgroundCoefficient, TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation]
    rw [OperatorField.operatorFieldComposition_sub_left]
  have hRaisedDiff
      (g gT gU gB : SmoothRiemannianMetric I M)
      (T U : SmoothCcTensor g 0 2)
      (hTtie : ∀ (x : M) (u v : TangentSpace I x),
        gT.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
      (hUtie : ∀ (x : M) (u v : TangentSpace I x),
        gU.inner x u v =
          g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
      (raised g gT gB -
          raised g gT g) -
        (raised g gU gB -
          raised g gU g) =
        Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 1
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (-lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g gB)) := by
    rw [hRaisedBgDiff g gT gB T hTtie,
      hRaisedBgDiff g gU gB U hUtie]
    rw [← hCometric, ← domDomCongrSection_sub]
    congr 2
    rw [pbLow_sub (I := I) (M := M) g T U g gB]
    module
  have hCoeffDiffDecomp
      (g gT gU gB : SmoothRiemannianMetric I M) :
      coeffDiff g gT gB -
          coeffDiff g gU gB =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
            (raised g gT gB -
              raised g gT g)
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT -
              Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU) +
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2
            ((raised g gT gB -
                raised g gT g) -
              (raised g gU gB -
                raised g gU g))
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU) := by
    let AT : SmoothCcTensor g 1 2 :=
      raised g gT gB -
        raised g gT g
    let AU : SmoothCcTensor g 1 2 :=
      raised g gU gB -
        raised g gU g
    let ST : SmoothCcTensor g 1 1 := Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT
    let SU : SmoothCcTensor g 1 1 := Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU
    rw [hCoeffEqComp g gT gB,
      hCoeffEqComp g gU gB]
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
  have hRaisedExists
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
            (raised g gT gB -
              raised g gT g) ≤ L ^ 2 ∧
          covariantJetNormSq (I := I) (M := M) g 2
            ((raised g gT gB -
                raised g gT g) -
              (raised g gU gB -
                raised g gU g)) ≤
            (D * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
              (2 : ℝ) (T - U)‖) ^ 2 := by
    obtain ⟨Kp, hKp, hpb⟩ :=
      Parabolic.RicciLinearization.pbLow_h2_mul (I := I) (M := M) hDim g gB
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
      raised g gT gB -
        raised g gT g
    let LU : SmoothCcTensor g 1 2 :=
      raised g gU gB -
        raised g gU g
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
          hRaisedBgDiff g gT gB T hTtie]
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
          simpa only [L] using htwo F0 D hF0 hD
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
          hRaisedDiff g gT gU gB T U hTtie hUtie]
      rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
        covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
          TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation,
        covariantJetNormSq_neg (I := I) (M := M) g 2]
      exact hPbD
    simpa only [LT, LU, N] using And.intro hLT hLD
  have hSharp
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
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT) ≤ S ^ 2 ∧
          covariantJetNormSq (I := I) (M := M) g 2
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU) ≤ S ^ 2 ∧
          covariantJetNormSq (I := I) (M := M) g 2
            (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT -
              Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU) ≤
            (C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
              (2 : ℝ) (T - U)‖) ^ 2  := by
    exact DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.exists_sharpFlatEndoCc_pairing_second_order_bounds hDim g hδ₀0 hδ₀
  obtain ⟨ρl, L, D, hρl, hL, hD, hleft⟩ :=
    hRaisedExists hDim g gB
  obtain ⟨ρs, S, C, hρs, hS, hC, hsharp⟩ :=
    hSharp hDim g hδ₀0 hδ₀
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 1 1 2
  let ρ : ℝ := min ρl ρs
  let P : ℝ := Ca * L * S
  let B : ℝ := 2 * (Ca * L * C + Ca * D * S)
  have hρ : 0 < ρ := lt_min hρl hρs
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hCa hL) hS
  have hB : 0 ≤ B :=
    mul_nonneg (by norm_num)
      (add_nonneg
        (mul_nonneg (mul_nonneg hCa hL) hC)
        (mul_nonneg (mul_nonneg hCa hD) hS))
  refine ⟨ρ, P, B, hρ, hP, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU hTHs hUHs
  dsimp only
  let N : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let LT : SmoothCcTensor g 1 2 :=
    raised g gT gB -
      raised g gT g
  let LU : SmoothCcTensor g 1 2 :=
    raised g gU gB -
      raised g gU g
  let ST : SmoothCcTensor g 1 1 := Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gT
  let SU : SmoothCcTensor g 1 1 := Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gU
  have hN : 0 ≤ N := norm_nonneg _
  have hTHsl : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρl := hTHs.trans (min_le_left _ _)
  have hTHss : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρs := hTHs.trans (min_le_right _ _)
  have hUHss : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρs := hUHs.trans (min_le_right _ _)
  obtain ⟨hLT, hLD⟩ := hleft gT gU T U hTtie hUtie hTHsl
  obtain ⟨hST, hSU, hSD⟩ :=
    hsharp gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU hTHss hUHss
  let V1 : SmoothCcTensor g 1 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 LT (ST - SU)
  let V2 : SmoothCcTensor g 1 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (LT - LU) SU
  let Z1 : ℝ := Ca * L * (C * N)
  let Z2 : ℝ := Ca * (D * N) * S
  have hZ1 : 0 ≤ Z1 :=
    mul_nonneg (mul_nonneg hCa hL) (mul_nonneg hC hN)
  have hZ2 : 0 ≤ Z2 :=
    mul_nonneg (mul_nonneg hCa (mul_nonneg hD hN)) hS
  have hPsiT : covariantJetNormSq (I := I) (M := M) g 2
      (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT gB -
        deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g) ≤ P ^ 2 := by
    change covariantJetNormSq (I := I) (M := M) g 2
      (coeffDiff g gT gB) ≤ P ^ 2
    rw [hCoeffEqComp g gT gB]
    simpa only [LT, ST, P] using
      happ LT ST L S hL hS hLT hST
  have hV1 : covariantJetNormSq (I := I) (M := M) g 2 V1 ≤ Z1 ^ 2 := by
    simpa only [V1, Z1] using
      happ LT (ST - SU) L (C * N) hL
        (mul_nonneg hC hN) hLT hSD
  have hV2 : covariantJetNormSq (I := I) (M := M) g 2 V2 ≤ Z2 ^ 2 := by
    simpa only [V2, Z2] using
      happ (LT - LU) SU (D * N) S
        (mul_nonneg hD hN) hS hLD hSU
  refine ⟨hPsiT, ?_⟩
  change covariantJetNormSq (I := I) (M := M) g 2
    (coeffDiff g gT gB -
      coeffDiff g gU gB) ≤ (B * N) ^ 2
  rw [hCoeffDiffDecomp g gT gU gB]
  change covariantJetNormSq (I := I) (M := M) g 2 (V1 + V2) ≤ (B * N) ^ 2
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (V1 + V2) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 V1 +
          covariantJetNormSq (I := I) (M := M) g 2 V2) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 V1 V2
    _ ≤ 2 * (Z1 ^ 2 + Z2 ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hV1 hV2) (by norm_num)
    _ ≤ (2 * (Z1 + Z2)) ^ 2 :=
      htwo Z1 Z2 hZ1 hZ2
    _ = (B * N) ^ 2 := by
      simp only [Z1, Z2, B]
      ring
lemma two_mul_two_sq_add_sq_add_sq_le_four_sum_sq
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (2 * (x ^ 2 + y ^ 2) + y ^ 2) ≤ (2 * (x + y + y)) ^ 2 := by
  nlinarith only [sq_nonneg y, mul_nonneg hx hy]

private lemma two_mul_add_pairing_le
    (l0 l1 c a d n : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hn : 0 ≤ n) :
    2 * (l0 * d + l1 * n + l1 * a * n + c * n) ≤
      (2 * l0) * d + (2 * (l1 + c)) * n + (2 * (l1 + c)) * a * n := by
  nlinarith only [mul_nonneg hc (mul_nonneg ha hn)]

noncomputable def deTurckLieFirstOrderBackgroundCoefficientDifference
    (g gT gB : SmoothRiemannianMetric I M) : SmoothCcTensor g 1 2 :=
  deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT gB -
    deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem slotExtend_add
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (P Q : SmoothCcTensor g r s) :
    OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s (P + Q) =
      OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s P +
        OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Q := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem reindexCoefficientInputSlots_add
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (P Q : SmoothCcTensor g r s) (σ : Equiv.Perm (Fin r)) :
    Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s (P + Q) σ =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s P σ +
        Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s Q σ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckLieTraceCoeffPiece_add
    (g gm : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (P Q : SmoothCcTensor g 1 2) :
    deTurckLieTraceCoeffPiece (I := I) (M := M) g gm σ ρ (P + Q) =
      deTurckLieTraceCoeffPiece (I := I) (M := M) g gm σ ρ P +
        deTurckLieTraceCoeffPiece (I := I) (M := M) g gm σ ρ Q := by
  unfold deTurckLieTraceCoeffPiece
  rw [slotExtend_add (I := I) (M := M), slotExtend_add (I := I) (M := M),
    OperatorField.operatorFieldComposition_add_right, reindexCoefficientInputSlots_add (I := I) (M := M)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem deTurckLieTraceCoeffPiece_sub
    (g gm : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (P Q : SmoothCcTensor g 1 2) :
    deTurckLieTraceCoeffPiece (I := I) (M := M) g gm σ ρ (P - Q) =
      deTurckLieTraceCoeffPiece (I := I) (M := M) g gm σ ρ P -
        deTurckLieTraceCoeffPiece (I := I) (M := M) g gm σ ρ Q := by
  unfold deTurckLieTraceCoeffPiece
  rw [OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.Basic.Spectral.slotExtend_sub, OperatorField.ccOperatorFieldComp_sub_right,
    reindex_sub_c1 (I := I) (M := M)]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieFirstOrderCoefficient_backgroundDifference_decomposition
    (g gm gB : SmoothRiemannianMetric I M) :
    deTurckLieFirstOrderCoeff (I := I) (M := M) g gm gB -
        deTurckLieFirstOrderCoeff (I := I) (M := M) g gm g =
      lieFirstOrderPiece (I := I) (M := M) g gm TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
          TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (lieFirstOrderFixCd (I := I) (M := M) g gB) +
        lieFirstOrderPiece (I := I) (M := M) g gm lieFirstOrderSigmaA
          (Equiv.refl (Fin 3)) (deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gm gB) +
        lieFirstOrderPiece (I := I) (M := M) g gm lieFirstOrderSigmaASwap
          (Equiv.refl (Fin 3)) (deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gm gB) := by
  rw [deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum
      (I := I) (M := M) g gm gB,
    deTurckLieFirstOrderCoeff_eq_lieFirstOrderPiece_sum
      (I := I) (M := M) g gm g,
    lieFirstOrder_connectionDifferenceBackground_decomp (I := I) (M := M) g gm gB,
    bgCcEqConn (I := I) (M := M) g gm,
    deTurckLieTraceCoeffPiece_add (I := I) (M := M)]
  unfold deTurckLieFirstOrderBackgroundCoefficientDifference
  change _ =
    deTurckLieTraceCoeffPiece (I := I) (M := M) g gm TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation (lieFirstOrderFixCd (I := I) (M := M) g gB) +
      deTurckLieTraceCoeffPiece (I := I) (M := M) g gm lieFirstOrderSigmaA
        (Equiv.refl (Fin 3))
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gm gB -
            deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gm g) +
      deTurckLieTraceCoeffPiece (I := I) (M := M) g gm lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3))
          (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gm gB -
            deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gm g)
  rw [deTurckLieTraceCoeffPiece_sub (I := I) (M := M),
    deTurckLieTraceCoeffPiece_sub (I := I) (M := M)]
  module

private theorem exists_deTurckLieFirstOrderCoefficient_backgroundDifference_difference_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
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
      let N := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          ((deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
              deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g) -
            (deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB -
              deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g)) ≤
        (B * N) ^ 2 := by
  obtain ⟨ρt, Ct, hρt, hCt, htracePair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρb, Tb, hρb, hTb, htraceBdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  obtain ⟨ρp, Pp, Bp, hρp, hPp, hBp, hpsi⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_deTurckLieFirstOrderBackgroundCoefficient_difference_pairing_secondOrder_bound (I := I) (M := M) hDim g gB hδ₀0 hδ₀
  obtain ⟨Cp, hCp, hpiece⟩ :=
    exists_deTurckLieTracePiece_pairing_h2_bound (I := I) (M := M) hDim g
  let F : SmoothCcTensor g 1 2 :=
    lieFirstOrderFixCd (I := I) (M := M) g gB
  let F0 : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 F)
  let B : ℝ :=
    2 * (Cp * Ct * F0 + 2 * (Cp * (Tb * Bp + Ct * Pp)))
  let ρ : ℝ := min ρt (min ρb ρp)
  have hF0 : 0 ≤ F0 := Real.sqrt_nonneg _
  have hF0sq : F0 ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 F := by
    simpa only [F0] using Real.sq_sqrt
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  have hρ : 0 < ρ := lt_min hρt (lt_min hρb hρp)
  refine ⟨ρ, B, hρ, hB, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU hTHs hUHs
  dsimp only
  let N : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hTHst : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρt := hTHs.trans (min_le_left _ _)
  have hUHst : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρt := hUHs.trans (min_le_left _ _)
  have hTHsb : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρb :=
    hTHs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUHsb : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρb :=
    hUHs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTHsp : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρp :=
    hTHs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hUHsp : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρp :=
    hUHs.trans ((min_le_right _ _).trans (min_le_right _ _))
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
        reindex_sub_c1 (I := I) (M := M)]
    rw [heq, covariantJetNormSq_reindexCoefficientInputSlots (I := I) (M := M)]
    simpa only [N] using
      htracePair T U gT gU hTtie hUtie hTHst hUHst
  have hPsiRaw := hpsi gT gU T U hT hU hTtie hUtie
    hδT_le hδT0 hδT hδU_le hδU0 hδU hTHsp hUHsp
  let PT : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gT gB
  let PU : SmoothCcTensor g 1 2 :=
    deTurckLieFirstOrderBackgroundCoefficientDifference (I := I) (M := M) g gU gB
  have hPT : covariantJetNormSq (I := I) (M := M) g 2 PT ≤ Pp ^ 2 := by
    simpa only [PT, deTurckLieFirstOrderBackgroundCoefficientDifference] using hPsiRaw.1
  have hPD : covariantJetNormSq (I := I) (M := M) g 2 (PT - PU) ≤
      (Bp * N) ^ 2 := by
    simpa only [PT, PU, deTurckLieFirstOrderBackgroundCoefficientDifference, N] using hPsiRaw.2
  have hFF : covariantJetNormSq (I := I) (M := M) g 2 (F - F) ≤
      (0 : ℝ) ^ 2 := by
    rw [sub_self]
    unfold covariantJetNormSq
    have hz (q : ℕ) : CovariantGradient.iteratedCovGrad (I := I) g 1 2 q
        (0 : SmoothCcTensor g 1 2) = 0 := by
      have h := DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul
        (I := I) (M := M) g 1 2 q
        (0 : ℝ) (0 : SmoothCcTensor g 1 2)
      simpa only [zero_smul] using h
    simp only [hz, norm_zero]
    norm_num
  have hFs : covariantJetNormSq (I := I) (M := M) g 2 F ≤ F0 ^ 2 :=
    hF0sq.symm.le
  let V0 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation F -
      lieFirstOrderPiece (I := I) (M := M) g gU TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation F
  let V1 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaA
        (Equiv.refl (Fin 3)) PT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaA
        (Equiv.refl (Fin 3)) PU
  let V2 : SmoothCcTensor g 3 2 :=
    lieFirstOrderPiece (I := I) (M := M) g gT lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) PT -
      lieFirstOrderPiece (I := I) (M := M) g gU lieFirstOrderSigmaASwap
        (Equiv.refl (Fin 3)) PU
  let Z0 : ℝ := Cp * (Tb * 0 + (Ct * N) * F0)
  let Z1 : ℝ := Cp * (Tb * (Bp * N) + (Ct * N) * Pp)
  have hZ0 : 0 ≤ Z0 := by
    dsimp only [Z0]
    positivity
  have hZ1 : 0 ≤ Z1 := by
    dsimp only [Z1]
    positivity
  have hV0 : covariantJetNormSq (I := I) (M := M) g 2 V0 ≤ Z0 ^ 2 := by
    simpa only [V0, Z0] using
      hpiece gT gU TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation F F
        Tb (Ct * N) F0 0 hTb (mul_nonneg hCt hN) hF0
        (by norm_num) (hTrU TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks) (hTrD TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks)
        hFs hFF
  have hV1 : covariantJetNormSq (I := I) (M := M) g 2 V1 ≤ Z1 ^ 2 := by
    simpa only [V1, Z1] using
      hpiece gT gU lieFirstOrderSigmaA (Equiv.refl (Fin 3)) PT PU
        Tb (Ct * N) Pp (Bp * N) hTb (mul_nonneg hCt hN) hPp
        (mul_nonneg hBp hN) (hTrU lieFirstOrderSigmaA)
        (hTrD lieFirstOrderSigmaA) hPT hPD
  have hV2 : covariantJetNormSq (I := I) (M := M) g 2 V2 ≤ Z1 ^ 2 := by
    simpa only [V2, Z1] using
      hpiece gT gU lieFirstOrderSigmaASwap (Equiv.refl (Fin 3)) PT PU
        Tb (Ct * N) Pp (Bp * N) hTb (mul_nonneg hCt hN) hPp
        (mul_nonneg hBp hN) (hTrU lieFirstOrderSigmaASwap)
        (hTrD lieFirstOrderSigmaASwap) hPT hPD
  have hcorr :
      (deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
          deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g) -
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB -
          deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g) =
      V0 + V1 + V2 := by
    rw [deTurckLieFirstOrderCoefficient_backgroundDifference_decomposition (I := I) (M := M) g gT gB,
      deTurckLieFirstOrderCoefficient_backgroundDifference_decomposition (I := I) (M := M) g gU gB]
    dsimp only [V0, V1, V2, PT, PU, F]
    module
  rw [hcorr]
  change covariantJetNormSq (I := I) (M := M) g 2 (V0 + V1 + V2) ≤
    (B * N) ^ 2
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
    _ ≤ 2 * (2 * (Z0 ^ 2 + Z1 ^ 2) + Z1 ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hV0 hV1) (by norm_num))
          hV2) (by norm_num)
    _ ≤ (2 * (Z0 + Z1 + Z1)) ^ 2 :=
      two_mul_two_sq_add_sq_add_sq_le_four_sum_sq Z0 Z1 hZ0 hZ1
    _ = (B * N) ^ 2 := by
      simp only [Z0, Z1, B]
      ring

theorem exists_deTurckLieFirstOrderCoefficient_backgroundDifference_pairing_secondOrder_bound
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
          (ccTensorBilinSymm (I := I) g U) δ),
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (A D3 : ℝ), 0 ≤ A → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      let D2 :=
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      covariantJetNormSq (I := I) (M := M) g 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
            deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB) ≤
        (B0 * D3 + B1 * D2 + B1 * A * D2) ^ 2 := by
  obtain ⟨ρs, L0, L1, hρs, hL0, hL1, hsame⟩ :=
    deTurckLieFirstOrder_pairing_h2_bound (I := I) (M := M) hDim g
  obtain ⟨ρc, C, hρc, hC, hcorr⟩ :=
    exists_deTurckLieFirstOrderCoefficient_backgroundDifference_difference_covariantJetNormSq_two_bound (I := I) (M := M) hDim g gB
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let ρ : ℝ := min ρs ρc
  let B0 : ℝ := 2 * L0
  let B1 : ℝ := 2 * (L1 + C)
  have hρ : 0 < ρ := lt_min hρs hρc
  have hB0 : 0 ≤ B0 := mul_nonneg (by norm_num) hL0
  have hB1 : 0 ≤ B1 :=
    mul_nonneg (by norm_num) (add_nonneg hL1 hC)
  refine ⟨ρ, B0, B1, hρ, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie
    δ hδ_le hδ0 hδT hδU hTHs hUHs A D3 hA hD3 hT3 hTU3
  dsimp only
  let N : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let S : ℝ := L0 * D3 + L1 * N + L1 * A * N
  let X : SmoothCcTensor g 3 2 :=
    deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g -
      deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g
  let Y : SmoothCcTensor g 3 2 :=
    (deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
        deTurckLieFirstOrderCoeff (I := I) (M := M) g gT g) -
      (deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB -
        deTurckLieFirstOrderCoeff (I := I) (M := M) g gU g)
  have hN : 0 ≤ N := norm_nonneg _
  have hS : 0 ≤ S := by
    dsimp only [S]
    positivity
  have hTHss : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρs := hTHs.trans (min_le_left _ _)
  have hUHss : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρs := hUHs.trans (min_le_left _ _)
  have hTHsc : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρc := hTHs.trans (min_le_right _ _)
  have hUHsc : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρc := hUHs.trans (min_le_right _ _)
  have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ S ^ 2 := by
    simpa only [X, S, N] using
      hsame gT gU T U hT hU hTtie hUtie hδ_le hδ0 hδT hδU
        hTHss hUHss A D3 hA hD3 hT3 hTU3
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ (C * N) ^ 2 := by
    simpa only [Y, N] using
      hcorr gT gU T U hT hU hTtie hUtie
        hδ_le hδ0 hδT hδ_le hδ0 hδU hTHsc hUHsc
  have hsplit :
      deTurckLieFirstOrderCoeff (I := I) (M := M) g gT gB -
          deTurckLieFirstOrderCoeff (I := I) (M := M) g gU gB =
        X + Y := by
    dsimp only [X, Y]
    module
  have hlin : 2 * (S + C * N) ≤
      B0 * D3 + B1 * N + B1 * A * N := by
    exact two_mul_add_pairing_le L0 L1 C A D3 N hC hA hN
  rw [hsplit]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (X + Y) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
          covariantJetNormSq (I := I) (M := M) g 2 Y) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y
    _ ≤ 2 * (S ^ 2 + (C * N) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ ≤ (2 * (S + C * N)) ^ 2 := by
      simpa only [mul_one] using
        two_mul_sq_add_sq_le_sq_two_mul_add_of_nonneg hS (mul_nonneg hC hN) zero_le_one
    _ ≤ (B0 * D3 + B1 * N + B1 * A * N) ^ 2 :=
      pow_le_pow_left₀
        (mul_nonneg (by norm_num) (add_nonneg hS (mul_nonneg hC hN)))
        hlin 2

end DifferentialGeometry.Analysis.Spectral
end
