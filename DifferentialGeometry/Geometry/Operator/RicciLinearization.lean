module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.Conversion
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.FamilySmoothness
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LieCovariantDerivative

public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Operator

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciContractionWeights_unitModel_eq_riemannKernel (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (x : M)
    (p q v0 v1 : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (ricciContractionWeightA (I := I) (M := M) g₀ S +
          ricciContractionWeightB (I := I) (M := M) g₀ S) x
        ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p q) v1 +
        smoothCcTensorBilinForm (I := I) g₀ S x q
          (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p v1) := by
  classical
  rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.unitModel_add (I := I) (M := M) g₀ 4
    (ricciContractionWeightA (I := I) (M := M) g₀ S) (ricciContractionWeightB (I := I) (M := M) g₀ S) x,
    add_apply]
  have hA : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (ricciContractionWeightA (I := I) (M := M) g₀ S) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p q) v1 := by
    rw [show ricciContractionWeightA (I := I) (M := M) g₀ S =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 (Equiv.swap (1 : Fin 6) 3)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S)) from rfl]
    rw [unitModel_ricciContractionWeight_eq_sum (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 6) 3) S x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    rw [tensorBilinearPairing_expand_left (I := I) (M := M) g₀ S x
      (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p q) v1]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 1))] =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x
          ![((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E), (v1 : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 5))] =
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p q)
          (smoothOrthoFrame (I := I) g₀ x e x) := by
      rw [show (![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            ((Equiv.swap (1 : Fin 6) 3) 5))] : Fin 4 → E) =
          ![(v0 : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (p : E), (q : E)] from by
        funext k
        fin_cases k <;> rfl]
      have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) v0,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g₀ x e x),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) p,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) q]
      with_unfolding_all
        exact hr
    rw [h1, h2]
    rw [Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ S x
      (smoothOrthoFrame (I := I) g₀ x e x) v1]
    ring
  have hB : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (ricciContractionWeightB (I := I) (M := M) g₀ S) x
      ![(v0 : E), (v1 : E), (p : E), (q : E)] =
      smoothCcTensorBilinForm (I := I) g₀ S x q (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p v1) := by
    rw [show ricciContractionWeightB (I := I) (M := M) g₀ S =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 0 6 ricciContractionWeightBPerm
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 6
              (Analysis.Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)) S)) from rfl]
    rw [unitModel_ricciContractionWeight_eq_sum (I := I) (M := M) g₀ ricciContractionWeightBPerm S x
      ![(v0 : E), (v1 : E), (p : E), (q : E)]]
    rw [tensorBilinearPairing_expand_right (I := I) (M := M) g₀ S x q
      (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p v1)]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 0)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 1))] =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x
          ![(q : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] := by
      refine congrArg _ ?_
      funext k
      fin_cases k <;> rfl
    have h2 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 5))] =
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x v0 p v1)
          (smoothOrthoFrame (I := I) g₀ x e x) := by
      rw [show (![((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 2)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 3)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 4)),
          ((Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
            (Fin.cons ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)
              ![(v0 : E), (v1 : E), (p : E), (q : E)]) : Fin 6 → E)
            (ricciContractionWeightBPerm 5))] : Fin 4 → E) =
          ![(v0 : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E),
            (p : E), (v1 : E)] from by
        funext k
        fin_cases k <;> rfl]
      have hr := riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x) v0,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x)
            (smoothOrthoFrame (I := I) g₀ x e x),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) p,
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) v1]
      with_unfolding_all
        exact hr
    rw [h1, h2]
    rw [show Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 S x
        ![(q : E), ((smoothOrthoFrame (I := I) g₀ x e x : TangentSpace I x) : E)] =
        smoothCcTensorBilinForm (I := I) g₀ S x q (smoothOrthoFrame (I := I) g₀ x e x) from
      Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ S x q
        (smoothOrthoFrame (I := I) g₀ x e x)]
    ring
  rw [hA, hB]

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem riemannPalatiniDecomposition_eq_curvatureActionKernel_symm
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (hq : Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.IsFramePairPartner qA qB) (s : ℝ) :
    Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ qA qB s =
      s • Curvature.curvatureActionKernelCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
        (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
        (Analysis.Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ T))
        (qA 0) (qA 1) (qA 2) (qA 3) := by
  have h0 := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 0)
  have h1 := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 1)
  have h2 := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 2)
  have h3 := Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.curvatureDecompositionMonomialCoeffField_unitValue_pair_eq_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (qA 3)
  rw [Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family, hq 0, hq 1, hq 2, hq 3]
  simp only [Equiv.Perm.mul_def, Curvature.curvatureActionKernelCoeffField]
  rw [← h0, ← h1, ← h2, ← h3]
  module

end Operator
end Geometry
end DifferentialGeometry
