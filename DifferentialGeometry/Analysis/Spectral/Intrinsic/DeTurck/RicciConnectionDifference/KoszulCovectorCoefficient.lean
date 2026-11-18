module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.TopOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedReindexedCoefficient
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem koszulCovectorCoefficient_apply
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hT : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g T x u v =
        ccTensorBilin (I := I) g T x v u) :
    ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (Geometry.Connection.koszulOp (I := I) (M := M) (g := g))
        (covGrad (I := I) (M := M) g 0 2 T) =
      koszulCovecCc (I := I) g T := by
  have hs := DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ccTensor02Symm_eq_self
    (I := I) (M := M) g T hT
  have hp (ρ : Equiv.Perm (Fin 3)) :
      operatorFieldApply (I := I) (M := M) g 3 3
          (permCoeff (I := I) (M := M) g ρ)
          (covGrad (I := I) (M := M) g 0 2 T) =
        domDomCongrSection (I := I) g ρ
          (covGrad (I := I) (M := M) g 0 2 T) := by
    simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using
      DifferentialGeometry.RicciFlow.IntrinsicSpectral.ccOperatorFieldComp_permCoeff_eq_domDomCongrSection
        (I := I) (M := M) g ρ (covGrad (I := I) (M := M) g 0 2 T)
  rw [operatorFieldComposition_zero_eq_operatorFieldApply, Geometry.Connection.koszulOp,
    operatorFieldApplication_smul_left, operatorFieldApplication_sub_left,
    operatorFieldApplication_add_left, hp, hp, hp]
  rw [koszulCovecCc, ccTensor02SymmCovGrad3, hs]

end DifferentialGeometry.Geometry.Connection

end
