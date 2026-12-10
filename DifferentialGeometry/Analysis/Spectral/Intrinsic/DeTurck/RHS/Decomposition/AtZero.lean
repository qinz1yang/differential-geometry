module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Decomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.LowCoefficient

@[expose] public section

noncomputable section

open Bundle Manifold
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def ricciDecompositionPermutations : Fin 4 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap (0 : Fin 4) 2, Equiv.swap (1 : Fin 4) 3,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3, 1]

def ricciDecompositionPairedPermutations : Fin 4 → Equiv.Perm (Fin 4) :=
  fun k => Equiv.swap (0 : Fin 4) 1 * ricciDecompositionPermutations k

def lieDecompositionQ : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
    Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
      Equiv.swap (0 : Fin 4) 1,
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]

def lieDecompositionEps : Fin 3 → ℝ := ![(-1 : ℝ), -1, 1]

def ricciDecomposition0
    (g g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 2 2 :=
  ricciOrderZeroRiemannCoeff (I := I) (M := M) g g +
    (2 : ℝ) •
      (Parabolic.RicciLinearization.ResidualCoefficient.ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g g₁ +
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g g₁ -
              Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g g)
            (ccInputSlotSwapField (I := I) (M := M) g) +
          (1 / 2 : ℝ) •
            Parabolic.RicciLinearization.ResidualCoefficient.ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g g₁ P -
          Parabolic.RicciLinearization.ResidualCoefficient.ricciContractionRemainderField (I := I) (M := M) g g₁ P))

def ricciDecomposition2
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 4 2 :=
  (2 : ℝ) • Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
    (I := I) (M := M) g T hδ hδZ ricciDecompositionPermutations ricciDecompositionPairedPermutations s

def lieDecomposition0
    (g g₁ g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g₁ g_bg -
    deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hδ hδZ
      lieDecompositionQ lieDecompositionEps s

def lieDecomposition2
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 4 2 :=
  Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family
    (I := I) (M := M) g T hδ hδZ lieDecompositionQ lieDecompositionEps s

def rhsDecomposition0
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 2 2 :=
  let g₁ := metricPerturbationPath (I := I) g T 0 hδ hδZ s
  (-2 : ℝ) • ricciPalatiniHalfCoefficient (I := I) (M := M) g g₁ +
    ricciDecomposition0 (I := I) (M := M) g g₁ (s • T) +
    (lieDecomposition0 (I := I) (M := M) g g₁ g_bg T hδ hδZ s +
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g₁ g_bg +
      lieCorrectionZeroField (I := I) (M := M) g g₁ g_bg)

def rhsDecomposition2
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g 4 2 :=
  ricciDecomposition2 (I := I) (M := M) g T hδ hδZ s +
    lieDecomposition2 (I := I) (M := M) g T hδ hδZ s

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma bilin_smul
    (g : SmoothRiemannianMetric I M) (c : ℝ) (S : SmoothCcTensor g 0 2)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilin (I := I) g (c • S) x v w =
      c * ccTensorBilin (I := I) g S x v w := by
  rw [MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorBilin_apply, MetricRealization.Reconstruction.ccTensorModel_smul,
    smul_apply, smul_eq_mul]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma ricciDecomposition2_eq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    ricciDecomposition2 (I := I) (M := M) g T hδ hδZ s =
      (2 * s : ℝ) • DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionKernelCoeffField
        (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ s)
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g T)
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g T)
        (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
        (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1 := by
  have hsymm : ccTensor02Symm (I := I) (M := M) g T = T :=
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g T hT
  rw [ricciDecomposition2,
    Geometry.Operator.riemannPalatiniDecomposition_eq_curvatureActionKernel_symm
      (I := I) (M := M) g T hδ hδZ
      ricciDecompositionPermutations ricciDecompositionPairedPermutations (fun _ => rfl) s,
    hsymm, smul_smul]
  rfl

omit [SigmaCompactSpace M] in
theorem ricciDecomposition_app
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ s)) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (ricciDecomposition0 (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ s) (s • T)) T +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
          (ricciDecomposition2 (I := I) (M := M) g T hδ hδZ s)
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      (metricPerturbationPath (I := I) g T 0 hδ hδZ s).inner y v w =
        g.inner y v w + ccTensorBilinSymm (I := I) g (s • T) y v w := by
    intro y v w
    rw [← show convexPerturbation (I := I) g T 0 s = s • T by
      rw [convexPerturbation, smul_zero, zero_add]]
    exact metricPerturbationPath_inner_of_mem (I := I) g T 0 hδ hδZ hs_mem y v w
  have hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g (s • T) x v w =
        ccTensorBilin (I := I) g (s • T) x w v := by
    intro x v w
    rw [bilin_smul (I := I) (M := M), bilin_smul (I := I) (M := M), hT x v w]
  have hprim :=
    Parabolic.RicciLinearization.ResidualCoefficient.ricci_curvature_coefficient_difference_apply_eq_residual_add_hessian
      (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ s) (s • T) htie hPsymm T
  have hC2 := ricciDecomposition2_eq (I := I) (M := M) g T hT hδ hδZ s
  rw [ricciDecomposition0, hC2, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
    OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
  rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_smul,
    OperatorField.Basic.Spectral.operatorFieldApplication_smul_right] at hprim
  have htwice :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ s)) T -
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g g) T =
      (2 : ℝ) • ((1 / 2 : ℝ) •
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s)) T -
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g g) T)) := by
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  rw [hprim] at htwice
  rw [sub_eq_iff_eq_add] at htwice
  rw [htwice]
  module

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieDecomposition_app
    (g g₁ g_bg : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    (s : ℝ) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g g₁ g_bg) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (lieDecomposition0 (I := I) (M := M) g g₁ g_bg T hδ hδZ s) T +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
          (lieDecomposition2 (I := I) (M := M) g T hδ hδZ s)
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
  rw [lieDecomposition0, lieDecomposition2, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left,
    deTurckLieTopOrderPairing_apply (I := I) (M := M) g T hδ hδZ lieDecompositionQ lieDecompositionEps s]
  abel

omit [SigmaCompactSpace M] in
theorem rhsLow0_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (DeTurckCoefficients.RHS.LowCoefficient.ricciDeTurckRemainderZeroOrderCoefficient
          (I := I) (M := M) g g_bg T 0 hδ hδZ s) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (rhsDecomposition0 (I := I) (M := M) g g_bg T hδ hδZ s) T +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
          (rhsDecomposition2 (I := I) (M := M) g T hδ hδZ s)
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
  have hRic := ricciDecomposition_app (I := I) (M := M) g T hT hδ_lt hδ hδZ hs
  have hLie := lieDecomposition_app (I := I) (M := M) g
    (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g_bg T hδ hδZ s
  rw [DeTurckCoefficients.RHS.LowCoefficient.ricciDeTurckRemainderZeroOrderCoefficient, rhsDecomposition0, rhsDecomposition2,
    Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm,
    ricciPalatiniHalfCoefficient]
  change
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        ((-2 : ℝ) •
            Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s) +
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g_bg +
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g_bg +
            lieCorrectionZeroField (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hδ hδZ s) g_bg)) T =
      _
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
  rw [hRic, hLie]
  module



end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition

end
