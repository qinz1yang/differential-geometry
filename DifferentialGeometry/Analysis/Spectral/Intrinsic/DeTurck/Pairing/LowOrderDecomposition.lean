module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Symmetry
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.DifferenceEnergy
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
public import DifferentialGeometry.Analysis.Estimates.FirstOrderInterpolation
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.MixedConnectionExpansion
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.Decomposition
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LinearizedCoreIdentity
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

@[expose] public section

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def firstOrderCoefficientAction (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
    operatorFieldApply (I := I) (M := M) g 3 2 C₁
      (iteratedCovGrad (I := I) g 0 2 1 W)

def metricPerturbationPathFromZero (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    {δ : Real}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) δ) (s : Real) :
    SmoothRiemannianMetric I M :=
  metricPerturbationPath (I := I) g W 0 hδ (gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) s

def backgroundZeroOrderCoefficient (g g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 2 :=
  (deTurckLieCoeffField (I := I) (M := M) g g g_bg +
      lieCorrectionZeroField (I := I) (M := M) g g g_bg) +
    metricPrincipalDefectCurvCoeff (I := I) g g

def backgroundFirstOrderCoefficient (g g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 2 :=
  deTurckLieFirstOrderCoeff (I := I) (M := M) g g g_bg

def metricDependentZeroOrderCoefficient (g g1 g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 2 :=
  (-2 : Real) •
      linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g g1 +
    ((deTurckLieCoeffField (I := I) (M := M) g g1 g_bg +
        lieCorrectionZeroField (I := I) (M := M) g g1 g_bg) +
      metricPrincipalDefectCurvCoeff (I := I) g g1) -
    backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg

def metricDependentFirstOrderCoefficient (g g1 g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 3 2 :=
  (-2 : Real) •
      linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g g1 +
    deTurckLieFirstOrderCoeff (I := I) (M := M) g g1 g_bg -
    backgroundFirstOrderCoefficient (I := I) (M := M) g g_bg

def backgroundLowOrderAction (g g_bg : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  firstOrderCoefficientAction (I := I) (M := M) g
    (backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg)
    (backgroundFirstOrderCoefficient (I := I) (M := M) g g_bg) W

def metricDependentLowOrderAction (g g1 g_bg : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  firstOrderCoefficientAction (I := I) (M := M) g
    (metricDependentZeroOrderCoefficient (I := I) (M := M) g g1 g_bg)
    (metricDependentFirstOrderCoefficient (I := I) (M := M) g g1 g_bg) W

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem lowOrderZeroCoefficient_eq_background_add_metricDependent
    (g g1 g_bg : SmoothRiemannianMetric I M) :
    let A0 :=
      (-2 : Real) •
          linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g g1 +
        (deTurckLieCoeffField (I := I) (M := M) g g1 g_bg +
          lieCorrectionZeroField (I := I) (M := M) g g1 g_bg)
    A0 + metricPrincipalDefectCurvCoeff (I := I) g g1 =
      backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg +
        metricDependentZeroOrderCoefficient (I := I) (M := M) g g1 g_bg := by
  dsimp only
  simp only [backgroundZeroOrderCoefficient, metricDependentZeroOrderCoefficient]
  abel

omit [SigmaCompactSpace M] in
theorem principalCoefficientAction_decomposition
    (g g1 : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 4 2
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g1)
        (iteratedCovGrad (I := I) g 0 2 2 W) =
      (rawTensorConnLapSmooth (I := I) g 0 2 W +
          deTurckPrincipalCometricTerm (I := I) (M := M) g g1 W) +
        operatorFieldApply (I := I) (M := M) g 2 2
          (metricPrincipalDefectCurvCoeff (I := I) g g1) W := by
  have hlap : rawTensorConnLapSmooth (I := I) g 0 2 W =
      operatorFieldApply (I := I) (M := M) g 4 2
        (cometricDoubleTraceCoefficient (I := I) (M := M) g g)
        (iteratedCovGrad (I := I) g 0 2 2 W) := by
    apply smoothCcTensor_ext_of_unitModel
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    exact rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
      (I := I) (M := M) g W x v
  rw [show deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g1 =
      cometricDoubleTraceCoefficient (I := I) (M := M) g g1 +
        (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g1 -
          cometricDoubleTraceCoefficient (I := I) (M := M) g g1) by abel]
  rw [operatorFieldApplication_add_left,
    metricPrincipalDefect_curvature_contraction (I := I) (M := M) g g1 W,
    iteratedCovGrad_zero, deTurckPrincipalCometricTerm,
    deTurckPrincipalCometricCoeff, operatorFieldApplication_sub_left, hlap]
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank Real E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem edgeLower_add
    (g : SmoothRiemannianMetric I M)
    (C0 D0 : SmoothCcTensor g 2 2) (C1 D1 : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) :
    firstOrderCoefficientAction (I := I) (M := M) g (C0 + D0) (C1 + D1) W =
      firstOrderCoefficientAction (I := I) (M := M) g C0 C1 W +
        firstOrderCoefficientAction (I := I) (M := M) g D0 D1 W := by
  simp only [firstOrderCoefficientAction, operatorFieldApplication_add_left]
  abel

def ricciDeTurckLowOrderAction (g g₁ : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  (rawTensorConnLapSmooth (I := I) g 0 2 W +
      deTurckPrincipalCometricTerm (I := I) (M := M) g g₁ W) +
    firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W

omit [SigmaCompactSpace M] in
theorem ricciDeTurckRhsSlope_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (hWsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g W x v w =
        smoothCcTensorBilinForm (I := I) g W x w v)
    {δ : Real} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) δ)
    (x : M) (v w : TangentSpace I x) {s : Real} (hs : s ∈ Set.Ioo (0 : Real) 1) :
    DeTurckCoefficients.rhsSumSlope (I := I) g g_bg W 0
        hδ_lt hδ (show (0 : Real) < 1 by norm_num)
        (gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) x v w s =
      unitModel (I := I) (M := M) g 2
        ((rawTensorConnLapSmooth (I := I) g 0 2 W +
            deTurckPrincipalCometricTerm (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hδ s) W) +
          (backgroundLowOrderAction (I := I) (M := M) g g_bg W +
            metricDependentLowOrderAction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hδ s) g_bg W)) x ![v, w] := by
  let gs : SmoothRiemannianMetric I M :=
    metricPerturbationPathFromZero (I := I) (M := M) g W hδ s
  let R0 : SmoothCcTensor g 2 2 :=
    DeTurckCoefficients.ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M)
      g g_bg W 0 hδ (gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) s
  let R1 : SmoothCcTensor g 3 2 :=
    DeTurckCoefficients.ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
      g g_bg W 0 hδ (gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) s
  have hlow0 : R0 + metricPrincipalDefectCurvCoeff (I := I) g gs =
      backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg +
        metricDependentZeroOrderCoefficient (I := I) (M := M) g gs g_bg := by
    simp only [R0, gs, metricPerturbationPathFromZero, DeTurckCoefficients.ricciDeTurckRemainderZeroOrderCoefficient,
      linearizedRicciConnectionDifferenceOrder0Coeff, backgroundZeroOrderCoefficient, metricDependentZeroOrderCoefficient]
    abel
  have hlow1 : R1 =
      backgroundFirstOrderCoefficient (I := I) (M := M) g g_bg +
        metricDependentFirstOrderCoefficient (I := I) (M := M) g gs g_bg := by
    simp only [R1, gs, metricPerturbationPathFromZero, DeTurckCoefficients.ricciDeTurckRemainderFirstOrderCoefficient,
      linearizedRicciConnectionDifferenceOrder1Coeff, backgroundFirstOrderCoefficient, metricDependentFirstOrderCoefficient]
    abel
  have htop := principalCoefficientAction_decomposition (I := I) (M := M) g gs W
  have hsmooth :
      operatorFieldApply (I := I) (M := M) g 2 2 R0 W +
          operatorFieldApply (I := I) (M := M) g 3 2 R1
            (iteratedCovGrad (I := I) g 0 2 1 W) +
          operatorFieldApply (I := I) (M := M) g 4 2
            (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs)
            (iteratedCovGrad (I := I) g 0 2 2 W) =
        (rawTensorConnLapSmooth (I := I) g 0 2 W +
            deTurckPrincipalCometricTerm (I := I) (M := M) g gs W) +
          (backgroundLowOrderAction (I := I) (M := M) g g_bg W +
            metricDependentLowOrderAction (I := I) (M := M) g gs g_bg W) := by
    rw [htop]
    calc
      operatorFieldApply (I := I) (M := M) g 2 2 R0 W +
            operatorFieldApply (I := I) (M := M) g 3 2 R1
              (iteratedCovGrad (I := I) g 0 2 1 W) +
            ((rawTensorConnLapSmooth (I := I) g 0 2 W +
                deTurckPrincipalCometricTerm (I := I) (M := M) g gs W) +
              operatorFieldApply (I := I) (M := M) g 2 2
                (metricPrincipalDefectCurvCoeff (I := I) g gs) W) =
          (rawTensorConnLapSmooth (I := I) g 0 2 W +
              deTurckPrincipalCometricTerm (I := I) (M := M) g gs W) +
            firstOrderCoefficientAction (I := I) (M := M) g
              (R0 + metricPrincipalDefectCurvCoeff (I := I) g gs) R1 W := by
                simp only [firstOrderCoefficientAction, operatorFieldApplication_add_left]
                abel
      _ = (rawTensorConnLapSmooth (I := I) g 0 2 W +
              deTurckPrincipalCometricTerm (I := I) (M := M) g gs W) +
            firstOrderCoefficientAction (I := I) (M := M) g
              (backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg +
                metricDependentZeroOrderCoefficient (I := I) (M := M) g gs g_bg)
              (backgroundFirstOrderCoefficient (I := I) (M := M) g g_bg +
                metricDependentFirstOrderCoefficient (I := I) (M := M) g gs g_bg) W := by
                  rw [hlow0, hlow1]
      _ = (rawTensorConnLapSmooth (I := I) g 0 2 W +
              deTurckPrincipalCometricTerm (I := I) (M := M) g gs W) +
            (backgroundLowOrderAction (I := I) (M := M) g g_bg W +
              metricDependentLowOrderAction (I := I) (M := M) g gs g_bg W) := by
                  rw [edgeLower_add]
                  rfl
  have hslope := DeTurckCoefficients.ricciDeTurckRemainderSlope_eq_terms
    (I := I) g g_bg W 0 hWsymm (smoothCcTensorBilinForm_zero_symm (I := I) (M := M) g)
      hδ_lt hδ (show (0 : Real) < 1 by norm_num)
      (gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) x v w hs
  simp only [sub_zero, iteratedCovGrad_zero] at hslope
  rw [hslope]
  change unitModel (I := I) (M := M) g 2
      (operatorFieldApply (I := I) (M := M) g 2 2 R0 W +
        operatorFieldApply (I := I) (M := M) g 3 2 R1
          (iteratedCovGrad (I := I) g 0 2 1 W) +
        operatorFieldApply (I := I) (M := M) g 4 2
          (deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs)
          (iteratedCovGrad (I := I) g 0 2 2 W)) x ![v, w] = _
  rw [hsmooth]

omit [NeZero (Module.finrank Real E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem firstOrderCoefficientAction_pairing_bound
    (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) {B₀ B₁ : Real}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hC₀ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
        (C₀.toSection x) ≤ B₀ ^ 2)
    (hC₁ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
        (C₁.toSection x) ≤ B₁ ^ 2) :
    tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W).toFun ≤
      (1 / 4 : Real) *
          ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
        (B₀ + B₁ ^ 2) * ‖W‖ ^ 2 := by
  have h := DifferentialGeometry.Analysis.Estimates.inner_add_comp_le
    (D := fun W : SmoothCcTensor g 0 2 => iteratedCovGrad (I := I) g 0 2 1 W)
    (A0 := fun W : SmoothCcTensor g 0 2 =>
      operatorFieldApply (I := I) (M := M) g 2 2 C₀ W)
    (A1 := fun U : SmoothCcTensor g 0 3 =>
      operatorFieldApply (I := I) (M := M) g 3 2 C₁ U)
    (fun W => operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g 2 2 C₀ W B₀ hB₀ hC₀)
    (fun U => operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g 3 2 C₁ U B₁ hB₁ hC₁)
    W
  simpa only [firstOrderCoefficientAction, SmoothCcTensor.inner_def] using h

theorem ricciDeTurckLowOrderAction_pairing_bound
    (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
        (W : SmoothCcTensor g 0 2) {B₀ B₁ δ : Real},
        0 ≤ B₀ → 0 ≤ B₁ → δ < 1 / 2 → 0 ≤ δ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g.inner y v w +
            ccTensorBilinSymm (I := I) g W y v w) →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g W) δ →
        ccTensor02Symm (I := I) (M := M) g W = W →
        δ / (1 - δ) + C * δ ≤ 1 / 2 →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            (C₀.toSection x) ≤ B₀ ^ 2) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 3 2 x
            (C₁.toSection x) ≤ B₁ ^ 2) →
        tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
            (ricciDeTurckLowOrderAction (I := I) (M := M) g g₁ C₀ C₁ W).toFun ≤
          -(1 / 4 : Real) *
              ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 +
            (B₀ + B₁ ^ 2) * ‖W‖ ^ 2 := by
  obtain ⟨C, hC, hprincipal⟩ := principalDifference_pairing_half_bound (I := I) (M := M) g
  refine ⟨C, hC, ?_⟩
  intro g₁ C₀ C₁ W B₀ B₁ δ hB₀ hB₁ hδ hδ0 htie hbound hsymm hsmall hC₀ hC₁
  have hp := hprincipal g₁ W hδ hδ0 htie hbound hsymm hsmall
  rw [SmoothCcTensor.norm_toL2] at hp
  have hlo := firstOrderCoefficientAction_pairing_bound (I := I) (M := M)
    g C₀ C₁ W hB₀ hB₁ hC₀ hC₁
  have hadd :
      tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
          (ricciDeTurckLowOrderAction (I := I) (M := M) g g₁ C₀ C₁ W).toFun =
        tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
            (rawTensorConnLapSmooth (I := I) g 0 2 W +
              deTurckPrincipalCometricTerm (I := I) (M := M) g g₁ W).toFun +
          tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
            (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W).toFun := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M) W
      (ricciDeTurckLowOrderAction (I := I) (M := M) g g₁ C₀ C₁ W),
      ← SmoothCcTensor.inner_def (I := I) (M := M) W
        (rawTensorConnLapSmooth (I := I) g 0 2 W +
          deTurckPrincipalCometricTerm (I := I) (M := M) g g₁ W),
      ← SmoothCcTensor.inner_def (I := I) (M := M) W
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)]
    simp only [ricciDeTurckLowOrderAction, inner_add_right]
  rw [hadd]
  nlinarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_slotExtendIter_two_apply
    (g : SmoothRiemannianMetric I M) (a b c : ℕ)
    (A : SmoothCcTensor g b c) (B : SmoothCcTensor g a b) :
    ccOperatorFieldComp (I := I) (M := M) g (a + 2) (b + 2) (c + 2)
        (slotExtendIter (I := I) (M := M) g b c 2 A)
        (slotExtendIter (I := I) (M := M) g a b 2 B) =
      slotExtendIter (I := I) (M := M) g a c 2
        (ccOperatorFieldComp (I := I) (M := M) g a b c A B) := by
  change ccOperatorFieldComp (I := I) (M := M) g ((a + 1) + 1) ((b + 1) + 1) ((c + 1) + 1)
      (slotExtend (I := I) (M := M) g (b + 1) (c + 1)
        (slotExtend (I := I) (M := M) g b c A))
      (slotExtend (I := I) (M := M) g (a + 1) (b + 1)
        (slotExtend (I := I) (M := M) g a b B)) =
    slotExtend (I := I) (M := M) g (a + 1) (c + 1)
      (slotExtend (I := I) (M := M) g a c
        (ccOperatorFieldComp (I := I) (M := M) g a b c A B))
  rw [operatorFieldComposition_slotExtend_apply (I := I) (M := M) g (a + 1) (b + 1) (c + 1)]
  rw [operatorFieldComposition_slotExtend_apply (I := I) (M := M) g a b c]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma slotExtendIter_two_zero_four_apply (g : SmoothRiemannianMetric I M)
    (K : SmoothCcTensor g 0 4) (x : M) (D : Tensor0SSpace 2 I x) :
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (slotExtendIter (I := I) (M := M) g 0 4 2 K).toSection x) D =
    Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from K.toSection x)
        (unitTensor (I := I) (M := M) x)) D := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro m
  beta_reduce
  set kappa : Tensor0SSpace 4 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from K.toSection x)
      (unitTensor (I := I) (M := M) x) with hkappa
  have hLHS : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (slotExtendIter (I := I) (M := M) g 0 4 2 K).toSection x) D) m =
      Tensor0SSpace.toModel D ![m 0, m 1] *
        Tensor0SSpace.toModel kappa (fun j : Fin 4 => m (Fin.natAdd 2 j)) := by
    rw [show
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          (slotExtendIter (I := I) (M := M) g 0 4 2 K).toSection x) D) =
          slotExtendFib (I := I) (M := M) 1 5 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 5 I x from
              (slotExtendIter (I := I) (M := M) g 0 4 1 K).toSection x) D
          from rfl]
    rw [show m = Fin.cons (m 0) (Fin.tail m) from (Fin.cons_self_tail m).symm]
    simp only [slotExtendFib]
    rw [DifferentialGeometry.Integral.Connection.slotExtendFib_apply_eval (I := I) (M := M) 1 5 x _ D
      (m 0) (Fin.tail m)]
    set D₁ : Tensor0SSpace 1 I x :=
      tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) with hD₁
    rw [show
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 5 I x from
          (slotExtendIter (I := I) (M := M) g 0 4 1 K).toSection x) D₁) =
          slotExtendFib (I := I) (M := M) 0 4 x
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from
              K.toSection x) D₁ from rfl]
    rw [show (Fin.tail m : Fin 5 → E) =
        Fin.cons (m 1) (fun j : Fin 4 => m (Fin.natAdd 2 j)) from by
      funext k
      fin_cases k <;> rfl]
    simp only [slotExtendFib]
    rw [DifferentialGeometry.Integral.Connection.slotExtendFib_apply_eval (I := I) (M := M) 0 4 x _ D₁
      (m 1) (fun j : Fin 4 => m (Fin.natAdd 2 j))]
    have hcurry0 :
        tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x D₁
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) =
          (Tensor0SSpace.toModel D₁ (fun _ : Fin 1 => m 1)) •
            unitTensor (I := I) (M := M) x := by
      apply Tensor0SSpace.toModel_injective
      apply ContinuousMultilinearMap.ext
      intro mm
      beta_reduce
      have h1 : Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 0 x D₁
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1))) mm =
          Tensor0SSpace.toModel D₁ (Fin.cons (m 1) mm) :=
        DifferentialGeometry.TensorMultilinear.tensor0S_curry_toModel_apply
          (I := I) (M := M) (n := 0) (T := D₁) (v0 := m 1) (vs := mm)
      rw [h1, Tensor0SSpace.toModel_smul, smul_apply]
      have hunit : Tensor0SSpace.toModel (unitTensor (I := I) (M := M) x) mm = 1 := by
        rw [unitTensor, Tensor0SSpace.toModel_ofModel]
        rfl
      rw [hunit, smul_eq_mul, mul_one]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => j.elim0) k
      rfl
    rw [hcurry0]
    rw [ContinuousLinearMap.map_smul]
    rw [← hkappa, Tensor0SSpace.toModel_smul,
      smul_apply, smul_eq_mul]
    have hD₁val : Tensor0SSpace.toModel D₁ (fun _ : Fin 1 => m 1) =
        Tensor0SSpace.toModel D ![m 0, m 1] := by
      rw [hD₁, TensorMultilinear.tensor0S_curry_toModel_apply
        (I := I) (M := M) (n := 1) (T := D) (v0 := m 0)
        (vs := fun _ : Fin 1 => m 1)]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hD₁val]
    first
      | rfl
      | (congr 1; first | rfl | (congr 1; funext k; fin_cases k <;> rfl))
  rw [hLHS, Tensor0SSpace.rightProductContinuousLinearMap_apply (I := I) x kappa D,
    Tensor0SSpace.toModel_ofModel,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  congr 1
  all_goals
    first
      | rfl
      | (congr 1; funext k; fin_cases k <;> rfl)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannCurvatureCoefficientField_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    riemannCurvatureCoefficientField (I := I) (M := M) g T - riemannCurvatureCoefficientField (I := I) (M := M) g U =
      riemannCurvatureCoefficientField (I := I) (M := M) g (T - U) := by
  simp only [riemannCurvatureCoefficientField, riemannCurvatureCoefficientField]
  rw [ccOperatorFieldComp_sub_right, ccOperatorFieldComp_sub_right]
  module

theorem exists_riemannCurvatureCoefficientField_covariantJetNormSq_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2),
        covariantJetNormSq (I := I) (M := M) g 2
            (riemannCurvatureCoefficientField (I := I) (M := M) g T) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 T := by
  obtain ⟨C₀, hC₀, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 0 2 4
  refine ⟨2 * (C₀ * covariantJetNormSq (I := I) (M := M) g 2
        (riemannLoweredContractionA (I := I) (M := M) g) +
      C₀ * covariantJetNormSq (I := I) (M := M) g 2
        (riemannLoweredContractionB (I := I) (M := M) g)), ?_, ?_⟩
  · have h1 : 0 ≤ C₀ * covariantJetNormSq (I := I) (M := M) g 2
        (riemannLoweredContractionA (I := I) (M := M) g) :=
      mul_nonneg hC₀ (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) g _)
    have h2 : 0 ≤ C₀ * covariantJetNormSq (I := I) (M := M) g 2
        (riemannLoweredContractionB (I := I) (M := M) g) :=
      mul_nonneg hC₀ (Analysis.Sobolev.covariantJetNormSq_nonneg (I := I) (M := M) g _)
    linarith
  intro T
  rw [riemannCurvatureCoefficientField]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (ccOperatorFieldComp (I := I) (M := M) g 0 2 4
            (riemannLoweredContractionA (I := I) (M := M) g) T +
          ccOperatorFieldComp (I := I) (M := M) g 0 2 4
            (riemannLoweredContractionB (I := I) (M := M) g) T) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 2 4
            (riemannLoweredContractionA (I := I) (M := M) g) T) +
        covariantJetNormSq (I := I) (M := M) g 2
          (ccOperatorFieldComp (I := I) (M := M) g 0 2 4
            (riemannLoweredContractionB (I := I) (M := M) g) T)) :=
      Analysis.Sobolev.covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
    _ ≤ 2 * (C₀ * covariantJetNormSq (I := I) (M := M) g 2
            (riemannLoweredContractionA (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2 T +
        C₀ * covariantJetNormSq (I := I) (M := M) g 2
            (riemannLoweredContractionB (I := I) (M := M) g) *
          covariantJetNormSq (I := I) (M := M) g 2 T) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (happ _ T) (happ _ T)) (by norm_num)
    _ = 2 * (C₀ * covariantJetNormSq (I := I) (M := M) g 2
          (riemannLoweredContractionA (I := I) (M := M) g) +
        C₀ * covariantJetNormSq (I := I) (M := M) g 2
          (riemannLoweredContractionB (I := I) (M := M) g)) *
        covariantJetNormSq (I := I) (M := M) g 2 T := by ring

end Spectral
end Analysis
end DifferentialGeometry

end
