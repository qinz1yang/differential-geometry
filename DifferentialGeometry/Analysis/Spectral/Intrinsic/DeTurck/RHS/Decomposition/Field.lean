module

public import DifferentialGeometry.Analysis.Calculus.MetricPerturbation.MetricDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.AtZero
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.Difference

public section

noncomputable section
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open Bundle Manifold
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
      [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem bilin_smul
    (g : SmoothRiemannianMetric I M) (a : Real)
    (A : SmoothCcTensor g 0 2) (x : M)
    (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g (a • A) x v w =
      a * ccTensorBilin (I := I) g A x v w := by
  rw [MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorModel_smul,
    smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem perturb_eq_diff
    (g g1 : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (v w : TangentSpace I x),
      g1.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g P x v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g P x v w =
        ccTensorBilin (I := I) g P x w v) :
    P = metricDifferenceCcTensor (I := I) (M := M) g g1 := by
  refine Tensor.CovGrad.RicciDeTurck.smoothCcTensor_ext_of_unitModel (I := I) (M := M) g (fun x => ?_)
  refine ContinuousMultilinearMap.ext (fun slots => ?_)
  let vt : Fin 2 → TangentSpace I x := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (slots i)
  have hslots : slots =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (vt 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (vt 1)] := by
    funext i
    fin_cases i <;> simp [vt]
  have hmodel :
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x (vt 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (vt 1)] : Fin 2 → E) =
        fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![vt 0, vt 1] : Fin 2 → TangentSpace I x) i) := by
    funext i
    fin_cases i <;> rfl
  have hunit : ∀ S : SmoothCcTensor g 0 2,
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 S x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((![vt 0, vt 1] : Fin 2 → TangentSpace I x) i)) =
        ccTensorBilin (I := I) g S x (vt 0) (vt 1) := by
    intro S
    with_unfolding_all
      change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g 2 S x ![vt 0, vt 1] =
        ccTensorBilin (I := I) g S x (vt 0) (vt 1)
      exact Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g S x (vt 0) (vt 1)
  rw [hslots, hmodel, hunit P,
    hunit (metricDifferenceCcTensor (I := I) (M := M) g g1),
    DifferentialGeometry.Analysis.Calculus.MetricPerturbation.metricDifference_ccBilin]
  rw [htie x (vt 0) (vt 1), ccTensorBilinSymm_apply,
    hPsymm x (vt 0) (vt 1)]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem cc22_ext_app
    (g : SmoothRiemannianMetric I M) (C D : SmoothCcTensor g 2 2)
    (h : ∀ W : SmoothCcTensor g 0 2,
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C W =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 D W) :
    C = D :=
  DifferentialGeometry.Geometry.Operator.operatorFieldApply_ext (g := g) h

omit [SigmaCompactSpace M] in
private theorem halfRiem_decomposition
    (g g1 : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (v w : TangentSpace I x),
      g1.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g P x v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g P x v w =
        ccTensorBilin (I := I) g P x w v) :
    (1 / 2 : Real) •
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g1 -
          Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g) =
      ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g g1 +
        backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g g1 +
        decompositionKernelContractionField (I := I) (M := M) g g1
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P)
          (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 := by
  classical
  have hP := perturb_eq_diff (I := I) (M := M) g g1 P htie hPsymm
  rw [hP]
  refine cc22_ext_app (I := I) (M := M) g _ _ (fun W => ?_)
  have hprim :=
    ricci_curvature_coefficient_difference_apply_eq_residual_add_hessian
      (I := I) (M := M) g g1 P htie hPsymm W
  rw [hP] at hprim
  simpa only [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left,
    backgroundRicciCommutatorDiffDecompositionRemainderField,
    operatorFieldApplication_decompositionKernelContractionField] using hprim

omit [SigmaCompactSpace M] in
theorem ricciDecomposition_eq
    (g g1 : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
    (htie : ∀ (x : M) (v w : TangentSpace I x),
      g1.inner x v w =
        g.inner x v w + ccTensorBilinSymm (I := I) g P x v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g P x v w =
        ccTensorBilin (I := I) g P x w v) :
    (-2 : Real) • ricciPalatiniHalfCoefficient (I := I) (M := M) g g1 +
        ricciDecomposition0 (I := I) (M := M) g g1 P =
      (-2 : Real) •
          Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g g1 -
        (2 : Real) •
          decompositionKernelContractionField (I := I) (M := M) g g1
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 P)
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 := by
  have hP := perturb_eq_diff (I := I) (M := M) g g1 P htie hPsymm
  have hhalf := halfRiem_decomposition (I := I) (M := M) g g1 P htie hPsymm
  have htwice :
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g1 -
          Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g =
        (2 : Real) • ((1 / 2 : Real) •
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g1 -
            Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g)) := by
    rw [smul_smul, show (2 : Real) * (1 / 2) = 1 by norm_num, one_smul]
  rw [hhalf] at htwice
  rw [sub_eq_iff_eq_add] at htwice
  rw [ricciPalatiniHalfCoefficient, ricciDecomposition0]
  rw [show
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g g1 -
            Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g g)
          (ccSlotSwapField (I := I) (M := M) g) +
        (1 / 2 : Real) •
          ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g g1 P -
        ricciContractionRemainderField (I := I) (M := M) g g1 P =
      backgroundRicciCommutatorDiffDecompositionRemainderField (I := I) (M := M) g g1 by
        rw [hP]
        rfl]
  rw [htwice]
  module

omit [SigmaCompactSpace M] in
theorem rhsDecomposition_eq
    (g g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) delta)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    (hdelta_lt : delta < 1) (s : Real) (hs : s ∈ Set.Icc (0 : Real) 1) :
    rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ s =
      (-2 : Real) •
          Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) -
        (2 : Real) •
          decompositionKernelContractionField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 (s • T))
            (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
            (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 +
        deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg +
        deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg +
        lieCorrectionZeroField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg -
        deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          lieDecompositionQ lieDecompositionEps s := by
  let P : SmoothCcTensor g 0 2 := s • T
  let g1 : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := delta) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g1.inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g P y v w := by
    intro y v w
    rw [← show convexPerturbation (I := I) g T 0 s = P by
      rw [convexPerturbation, smul_zero, zero_add]]
    exact metricPerturbationPath_inner_of_mem
      (I := I) g T 0 hdelta hdeltaZ hs_mem y v w
  have hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g P x v w =
        ccTensorBilin (I := I) g P x w v := by
    intro x v w
    dsimp only [P]
    rw [bilin_smul (I := I) (M := M),
      bilin_smul (I := I) (M := M), hTsymm x v w]
  rw [rhsDecomposition0]
  rw [ricciDecomposition_eq (I := I) (M := M) g g1 P htie hPsymm]
  rw [lieDecomposition0]
  rw [show
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g1 g_bg -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
            lieDecompositionQ lieDecompositionEps s +
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g1 g_bg +
          lieCorrectionZeroField (I := I) (M := M) g g1 g_bg =
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g1 g_bg +
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g1 g_bg) +
          lieCorrectionZeroField (I := I) (M := M) g g1 g_bg -
          deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
            lieDecompositionQ lieDecompositionEps s by module]
  module

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition
