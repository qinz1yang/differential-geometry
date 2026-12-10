module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.BackgroundDifference

@[expose] public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Operator.Curvature

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

def riemannCoefficient (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) : SmoothCcTensor g₀ 0 2 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
    (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁) W

def algebraicCoefficient (g₀ g₁ : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g₀ 0 2) (W : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 2 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
    (ricciOrderZeroConnectionDifferenceCommutatorCoefficientField (I := I) (M := M) g₀ g₁
      + (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 2 2
            (Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₁
              - Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g₀ g₀)
            (ccInputSlotSwapField (I := I) (M := M) g₀)
          + (1 / 2 : ℝ) •
              ricciCovariantTermSharpGradKoszulResidualField (I := I) (M := M) g₀ g₁ P
          - ricciContractionRemainderField (I := I) (M := M) g₀ g₁ P)) W

def curvatureKernel (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (G : SmoothCcTensor g₀ 0 4) :
    SmoothCcTensor g₀ 0 2 :=
  OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
    (curvatureActionKernelCoeffField (I := I) (M := M) g₀ g₁
      (ccTensorUnitValueSection (I := I) (M := M) g₀ W)
      (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ W)
      (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (1 : Fin 4) 3)
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) 1) G

theorem riemannCoefficientDifference_eq_algebraic_add_curvatureAction_hessian
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ P y v w)
    (hPsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ P x v w = smoothCcTensorBilinForm (I := I) g₀ P x w v)
    (W : SmoothCcTensor g₀ 0 2) :
    (1 / 2 : ℝ) •
        (riemannCoefficient (I := I) g₀ g₁ W - riemannCoefficient (I := I) g₀ g₀ W) =
      algebraicCoefficient (I := I) g₀ g₁ P W
        + curvatureKernel (I := I) g₀ g₁ W (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P) := by
  rw [riemannCoefficient, riemannCoefficient, algebraicCoefficient, curvatureKernel]
  exact ricci_curvature_coefficient_difference_apply_eq_residual_add_hessian
    (I := I) (M := M) g₀ g₁ P htie hPsymm W

end DifferentialGeometry.Geometry.Operator.Curvature
