module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.TopOrderBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.PathIntegral
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedReindexedCoefficient
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant

public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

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
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 3 3
        (DeTurck.RicciConnectionDifference.koszulOp (I := I) (M := M) (g := g))
        (covGrad (I := I) (M := M) g 0 2 T) =
      DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g T := by
  have hs := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self
    (I := I) (M := M) g T hT
  have hp (ρ : Equiv.Perm (Fin 3)) :
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 3
          (permCoeff (I := I) (M := M) g ρ)
          (covGrad (I := I) (M := M) g 0 2 T) =
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g ρ
          (covGrad (I := I) (M := M) g 0 2 T) := by
    simpa only [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
      DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ccOperatorFieldComp_permCoeff_eq_domDomCongrSection
        (I := I) (M := M) g ρ (covGrad (I := I) (M := M) g 0 2 T)
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply, DeTurck.RicciConnectionDifference.koszulOp,
    DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_sub_left,
    DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_left, hp, hp, hp]
  rw [DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc, Tensor.CovGrad.ConnectionDifference.ccTensor02SymmCovGrad3, hs]

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference

end
