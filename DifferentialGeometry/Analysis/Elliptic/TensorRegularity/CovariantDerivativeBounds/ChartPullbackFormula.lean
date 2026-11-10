module

public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartPullback

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Integral.L2 (SmoothCcTensor)

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

local instance chartPulledCovApply_leviCivitaConnectionSmooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric J N) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := J) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_eq_leviCivitaConnection (I := J) g ▸
    DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := J) g


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem chart_pulled_covApply_explicit_formula_target_smoothCc
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s)
    (B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {y : E} (hy_target : y ∈ (extChartAt I α).target)
    (hy_good : (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α) :
    (tensorRSChartESectionRepr (I := I) r s α
        (covApply (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g)) B.toFun
          (fun b : M => T.toSection b)) ∘
          (extChartAt I α).symm) y =
      fderiv ℝ
        (tensorRSChartESectionRepr (I := I) r s α
          (fun b : M => T.toSection b) ∘
          (extChartAt I α).symm) y
        (trivToE (I := I) α ((extChartAt I α).symm y)
          (B.toFun ((extChartAt I α).symm y)))
      + ∑ k : Fin r,
          (trivializationAt (TensorRSModel r s ℝ E)
              (fun y' : M => TensorRSSpace r s I y') α).continuousLinearMapAt
            ℝ ((extChartAt I α).symm y)
            (chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b : M => T.toSection b) B.toFun
              ((extChartAt I α).symm y) k)
      - ∑ l : Fin s,
          (trivializationAt (TensorRSModel r s ℝ E)
              (fun y' : M => TensorRSSpace r s I y') α).continuousLinearMapAt
            ℝ ((extChartAt I α).symm y)
            (chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b : M => T.toSection b) B.toFun
              ((extChartAt I α).symm y) l) :=
  chart_pulled_covApply_eq_fderiv_add_slotCorrections_target (I := I) (M := M)
    g r s α T.toSection B hy_target hy_good

end Elliptic
end Analysis
end DifferentialGeometry

end
