module
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.JetBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.CometricRaise
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferenceBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.LowOrderKappaBounds
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.MetricComparisonStability
@[expose] public section
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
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
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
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
        cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g Geometry.Connection.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g gT gB))
  let coeffDiff : ∀ (g gT gB : SmoothRiemannianMetric I M), SmoothCcTensor g 1 2 :=
      fun g gT gB =>
        deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT gB -
          deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g gT g
  have hCometric
      (g : SmoothRiemannianMetric I M) (s : ℕ)
      (A B : SmoothCcTensor g 0 (s + 2)) :
      cometricRaiseSlot0Field (I := I) (M := M) g s (A - B) =
        cometricRaiseSlot0Field (I := I) (M := M) g s A -
          cometricRaiseSlot0Field (I := I) (M := M) g s B := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rw [show
        (cometricRaiseSlot0Field (I := I) (M := M) g s A -
          cometricRaiseSlot0Field (I := I) (M := M) g s B).toSection x =
        (cometricRaiseSlot0Field (I := I) (M := M) g s A).toSection x -
          (cometricRaiseSlot0Field (I := I) (M := M) g s B).toSection x from by
      rw [SmoothCcTensor.toSection_sub]
      rfl]
    rw [cometricRaiseSlot0Field_toSection,
      cometricRaiseSlot0Field_toSection,
      cometricRaiseSlot0Field_toSection]
    rw [show
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          (A - B).toSection x) (unitTensor (I := I) (M := M) x) =
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          A.toSection x) (unitTensor (I := I) (M := M) x) -
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          B.toSection x) (unitTensor (I := I) (M := M) x) from by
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
        -lieCorrectionZeroKappa (I := I) (M := M) g g gB -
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
        cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g Geometry.Connection.connectionDifferenceLowOrderPermutation
            (-lieCorrectionZeroKappa (I := I) (M := M) g g gB -
              lieCorrectionZeroPbLow (I := I) (M := M) g T g gB)) := by
    simp only [raised]
    rw [← hCometric, ← domDomCongrSection_sub,
      hLowerBgDiff g gT gB T htie]
  have hCoeffEqComp
      (g gT gB : SmoothRiemannianMetric I M) :
      coeffDiff g gT gB =
        ccOperatorFieldComp (I := I) (M := M) g 1 1 2
          (raised g gT gB -
            raised g gT g)
          (sharpFlatEndoCc (I := I) g gT) := by
    simp only [coeffDiff, raised, deTurckLieFirstOrderBackgroundCoefficient, Geometry.Connection.connectionDifferenceLowOrderPermutation]
    rw [operatorFieldComposition_sub_left]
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
        cometricRaiseSlot0Field (I := I) (M := M) g 1
          (domDomCongrSection (I := I) g Geometry.Connection.connectionDifferenceLowOrderPermutation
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
        ccOperatorFieldComp (I := I) (M := M) g 1 1 2
            (raised g gT gB -
              raised g gT g)
            (sharpFlatEndoCc (I := I) g gT -
              sharpFlatEndoCc (I := I) g gU) +
          ccOperatorFieldComp (I := I) (M := M) g 1 1 2
            ((raised g gT gB -
                raised g gT g) -
              (raised g gU gB -
                raised g gU g))
            (sharpFlatEndoCc (I := I) g gU) := by
    let AT : SmoothCcTensor g 1 2 :=
      raised g gT gB -
        raised g gT g
    let AU : SmoothCcTensor g 1 2 :=
      raised g gU gB -
        raised g gU g
    let ST : SmoothCcTensor g 1 1 := sharpFlatEndoCc (I := I) g gT
    let SU : SmoothCcTensor g 1 1 := sharpFlatEndoCc (I := I) g gU
    rw [hCoeffEqComp g gT gB,
      hCoeffEqComp g gU gB]
    change ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT ST -
        ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AU SU =
      ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT (ST - SU) +
        ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (AT - AU) SU
    have hR : ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT (ST - SU) =
        ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT ST -
          ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT SU := by
      rw [ccOperatorFieldComp_sub_right]
    have hL : ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (AT - AU) SU =
        ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AT SU -
          ccOperatorFieldComp (I := I) (M := M) g 1 1 2 AU SU := by
      rw [operatorFieldComposition_sub_left]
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
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (raised g gT gB -
              raised g gT g) ≤ L ^ 2 ∧
          covariantJetNormSq (I := I) (M := M) g 2
            ((raised g gT gB -
                raised g gT g) -
              (raised g gU gB -
                raised g gU g)) ≤
            (D * ‖ccTensorToHs (I := I) (M := M) g 2
              (2 : ℝ) (T - U)‖) ^ 2 := by
    obtain ⟨Kp, hKp, hpb⟩ :=
      pbLow_h2_mul (I := I) (M := M) hDim g gB
    obtain ⟨Ch, hCh, hhs⟩ :=
      hs2_low2 (I := I) (M := M) g 2
    let F : SmoothCcTensor g 0 3 :=
      -lieCorrectionZeroKappa (I := I) (M := M) g g gB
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
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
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
            (Ch * ‖ccTensorToHs (I := I) (M := M) g 2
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
          cometricRaiseSlot0Field (I := I) (M := M) g 1
            (domDomCongrSection (I := I) g Geometry.Connection.connectionDifferenceLowOrderPermutation (F - PbT)) by
        simpa only [LT, F, PbT] using
          hRaisedBgDiff g gT gB T hTtie]
      rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
        covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
          Geometry.Connection.connectionDifferenceLowOrderPermutation (F - PbT)]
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
          cometricRaiseSlot0Field (I := I) (M := M) g 1
            (domDomCongrSection (I := I) g Geometry.Connection.connectionDifferenceLowOrderPermutation
              (-lieCorrectionZeroPbLow (I := I) (M := M) g (T - U) g gB)) by
        simpa only [LT, LU] using
          hRaisedDiff g gT gU gB T U hTtie hUtie]
      rw [covariantJetNormSq_cometricRaiseSlot0Field (I := I) (M := M) g 1 2,
        covariantJetNormSq_domDomCongrSection (I := I) (M := M) g
          Geometry.Connection.connectionDifferenceLowOrderPermutation,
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
          (_hδT : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δT)
          (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
          (_hδU : gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g U) δU),
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (sharpFlatEndoCc (I := I) g gT) ≤ S ^ 2 ∧
          covariantJetNormSq (I := I) (M := M) g 2
            (sharpFlatEndoCc (I := I) g gU) ≤ S ^ 2 ∧
          covariantJetNormSq (I := I) (M := M) g 2
            (sharpFlatEndoCc (I := I) g gT -
              sharpFlatEndoCc (I := I) g gU) ≤
            (C * ‖ccTensorToHs (I := I) (M := M) g 2
              (2 : ℝ) (T - U)‖) ^ 2  := by
    exact DifferentialGeometry.Geometry.Metric.exists_sharpFlatEndoCc_pairing_second_order_bounds hDim g hδ₀0 hδ₀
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
    ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  let LT : SmoothCcTensor g 1 2 :=
    raised g gT gB -
      raised g gT g
  let LU : SmoothCcTensor g 1 2 :=
    raised g gU gB -
      raised g gU g
  let ST : SmoothCcTensor g 1 1 := sharpFlatEndoCc (I := I) g gT
  let SU : SmoothCcTensor g 1 1 := sharpFlatEndoCc (I := I) g gU
  have hN : 0 ≤ N := norm_nonneg _
  have hTHsl : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρl := hTHs.trans (min_le_left _ _)
  have hTHss : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) T‖ ≤ ρs := hTHs.trans (min_le_right _ _)
  have hUHss : ‖ccTensorToHs (I := I) (M := M) g 2
      (2 : ℝ) U‖ ≤ ρs := hUHs.trans (min_le_right _ _)
  obtain ⟨hLT, hLD⟩ := hleft gT gU T U hTtie hUtie hTHsl
  obtain ⟨hST, hSU, hSD⟩ :=
    hsharp gT gU T U hT hU hTtie hUtie
      hδT_le hδT0 hδT hδU_le hδU0 hδU hTHss hUHss
  let V1 : SmoothCcTensor g 1 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 1 1 2 LT (ST - SU)
  let V2 : SmoothCcTensor g 1 2 :=
    ccOperatorFieldComp (I := I) (M := M) g 1 1 2 (LT - LU) SU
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
end DifferentialGeometry.Analysis.Spectral
end
