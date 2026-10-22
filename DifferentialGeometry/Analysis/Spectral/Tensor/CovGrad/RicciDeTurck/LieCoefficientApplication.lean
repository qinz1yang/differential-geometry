import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.L2JetBound

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_add2_apply_local (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2 (S + S') x v =
      unitModel (I := I) (M := M) g₀ 2 S x v + unitModel (I := I) (M := M) g₀ 2 S' x v := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, Tensor0SSpace.toModel_add, add_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_sub2_apply_local (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2 (S - S') x v =
      unitModel (I := I) (M := M) g₀ 2 S x v - unitModel (I := I) (M := M) g₀ 2 S' x v := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, Tensor0SSpace.toModel_sub, sub_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckLieTraceCoeff_apply_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 4)) (D : SmoothCcTensor g₀ 0 4) (x : M)
    (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ) D) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr σ (unitModel (I := I) (M := M) g₀ 4 D x)
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          D.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieTraceCoeff (I := I) (M := M) g₀ g₁ σ).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          D.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieTraceCoeff_toSection]
  rw [show (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (show Tensor0SBundle.TensorRSSpace 4 2 I x from deTurckLieTraceFib (I := I) g₁ σ x))
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          D.toSection x) (unitTensor (I := I) (M := M) x)) =
      deTurckLieTraceFib (I := I) g₁ σ x
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          D.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieTraceFib, ContinuousLinearMap.comp_apply, domDomCongrFibPerm_apply,
    cometricDoubleTraceFib_toModel, Tensor0SSpace.toModel_ofModel, modelDoubleTrace_apply]
  simp only [unitModel]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckLieSecondOrderPrincipalCoeff_apply_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (D : SmoothCcTensor g₀ 0 4) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (deTurckLieSecondOrderPrincipalCoeff (I := I) g₀ g₁) D) x v =
      ((∑ k : Fin (Module.finrank ℝ E),
          unitModel (I := I) (M := M) g₀ 4 D x
            ![v 0,
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)),
              v 1, (Module.finBasis ℝ E) k])
        + ∑ k : Fin (Module.finrank ℝ E),
            unitModel (I := I) (M := M) g₀ 4 D x
              ![v 1,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)),
                v 0, (Module.finBasis ℝ E) k])
      - ∑ k : Fin (Module.finrank ℝ E),
          unitModel (I := I) (M := M) g₀ 4 D x
            ![v 0, v 1,
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)),
              (Module.finBasis ℝ E) k] := by
  rw [deTurckLieSecondOrderPrincipalCoeff, operatorFieldApplication_sub_left,
    operatorFieldApplication_add_left,
    unitModel_sub2_apply_local, unitModel_add2_apply_local,
    deTurckLieTraceCoeff_apply_eq, deTurckLieTraceCoeff_apply_eq,
    traceHessianCoeff_apply_eq]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      exact congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 D x t)
        (by funext i; fin_cases i <;> rfl)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      exact congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 D x t)
        (by funext i; fin_cases i <;> rfl)
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg (fun t : Fin 4 → E => unitModel (I := I) (M := M) g₀ 4 D x t)
      (by funext i; fin_cases i <;> rfl)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma interior_product_toModel_eval (s : ℕ) (x : M) (v : TangentSpace I x)
    (D : Tensor0SBundle.Tensor0SSpace (s + 1) I x) (w : Fin s → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) w =
      Tensor0SBundle.Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
          w) := by
  have h1 : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x v D) =
      Tensor0SBundle.modelInteriorProduct (𝕜 := ℝ) (E := E) s
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v)
        (Tensor0SBundle.Tensor0SSpace.toModel D) := rfl
  rw [h1]
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma connectionDifferenceFib_toModel_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SBundle.Tensor0SSpace 1 I x) (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x) om) w =
      Tensor0SBundle.Tensor0SSpace.toModel om
        (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1)))) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma deTurckLiePairTraceFib_toModel_eval (g₁ gA gB : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x)
    (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLiePairTraceFib (I := I) g₁ σ x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ gA gB x) D) w =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr σ
          (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
            (Tensor0SBundle.Tensor0SSpace.toModel D)
            (Tensor0SBundle.Tensor0SSpace.toModel
              (metricConnectionDifferenceLoweredFib (I := I) g₁ gA gB x)))
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis l)))
            (Fin.cons ((Module.finBasis ℝ E) l)
              (Fin.cons (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                (Fin.cons ((Module.finBasis ℝ E) k) w)))) := by
  rw [deTurckLiePairTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply,
    Tensor0SSpace.toModel_ofModel, cometricDoubleTraceFib_toModel,
    cometricDoubleTraceFib_toModel, Tensor0SSpace.toModel_ofModel]
  simp only [modelDoubleTrace_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma deTurckLieKoszulTraceFib_toModel_eval (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x)
    (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieKoszulTraceFib (I := I) g₀ g₁ σ x D) w =
      ∑ k : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr σ (Tensor0SBundle.Tensor0SSpace.toModel D)
          ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (Module.finBasis ℝ E) k,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1)))] := by
  rw [deTurckLieKoszulTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    connectionDifferenceFib_toModel_eval, cometricDoubleTraceFib_toModel, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply,
    Tensor0SSpace.toModel_ofModel, modelDoubleTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine congrArg _ ?_
  funext i
  fin_cases i <;> rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrderCoreFib_toModel_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (a b : E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) ![a, b] =
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![a,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm b)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) l)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k)))
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![a,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) l))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm b))
      - Tensor0SBundle.Tensor0SSpace.toModel D
          ![a, b,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                b,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) l)))
      - (∑ k : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm b)),
              (Module.finBasis ℝ E) k])
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                b,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) l)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k))) := by
  have hS2 : Tensor0SBundle.Tensor0SSpace.toModel
      (deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermInnerTwo x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D) ![a, b] =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
            ![a,
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm b)
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) l)))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) := by
    rw [deTurckLiePairTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    congr 1
    · exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl)
  have hB : Tensor0SBundle.Tensor0SSpace.toModel
      (deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermCorrection x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x) D) ![a, b] =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
            ![a,
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) l))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k)))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm b) := by
    rw [deTurckLiePairTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    congr 1
    · exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl)
  have hT2 : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 2 x
        ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 3 deTurckLieFirstOrderVecSlotPerm x D)) ![a, b] =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![a, b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)] := by
    rw [interior_product_toModel_eval, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply,
      Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
      (by funext i; fin_cases i <;> rfl)
  have hT3 : Tensor0SBundle.Tensor0SSpace.toModel
      (deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermOuterZero x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D) ![a, b] =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              b,
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k)))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) l)) := by
    rw [deTurckLiePairTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    congr 1
    · exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl)
  have hT4 : Tensor0SBundle.Tensor0SSpace.toModel
      (deTurckLieKoszulTraceFib (I := I) g₀ g₁ deTurckLieFirstOrderKoszulMidPerm x D) ![a, b] =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm b)),
            (Module.finBasis ℝ E) k] := by
    rw [deTurckLieKoszulTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
      (by funext i; fin_cases i <;> rfl)
  have hT5 : Tensor0SBundle.Tensor0SSpace.toModel
      (deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermOuterTwo x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D) ![a, b] =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              b,
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) l)))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) := by
    rw [deTurckLiePairTraceFib_toModel_eval]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    congr 1
    · exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl)
  rw [deTurckLieFirstOrderCoreFib]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    Tensor0SSpace.toModel_sub]
  rw [hS2, hB, hT2, hT3, hT4, hT5]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrderCoreFib_toModel_eval' (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (w : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) w =
      (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![w 0,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) l)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k)))
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![w 0,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) l))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1)))
      - Tensor0SBundle.Tensor0SSpace.toModel D
          ![w 0, w 1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                w 1,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) l)))
      - (∑ k : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))),
              (Module.finBasis ℝ E) k])
      - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.toModel D
              ![cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis l)),
                w 1,
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))] *
            g₁.inner x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) l)))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) k))) := by
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hw]
  exact deTurckLieFirstOrderCoreFib_toModel_eval (I := I) g₀ g₁ g_bg x D (w 0) (w 1)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrder_swapCore_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x
          (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D)) v =
      Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) ![v 1, v 0] := by
  rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply, Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg (fun t : Fin 2 → E => Tensor0SBundle.Tensor0SSpace.toModel
    (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x D) t)
    (by funext i; fin_cases i <;> rfl)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrder_interiorProduct_eval (g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 2 x
          ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x) D) v =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x),
          v 0, v 1] := by
  rw [interior_product_toModel_eval]
  exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
    (by funext i; fin_cases i <;> rfl)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrder_koszulZero_eval (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (deTurckLieKoszulTraceFib (I := I) g₀ g₁ deTurckLieFirstOrderKoszulZeroPerm x D) v =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))),
            cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (Module.finBasis ℝ E) k] := by
  rw [deTurckLieKoszulTraceFib_toModel_eval]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg (fun t : Fin 3 → E => Tensor0SBundle.Tensor0SSpace.toModel D t)
    (by funext i; fin_cases i <;> rfl)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckLieFirstOrderCoeff_apply_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (D : SmoothCcTensor g₀ 0 3) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 3 2
          (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg) D) x v =
      unitModel (I := I) (M := M) g₀ 3 D x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x),
            v 0, v 1]
      + ((∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            unitModel (I := I) (M := M) g₀ 3 D x
                ![v 0,
                  cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis l)),
                  cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))] *
              g₁.inner x
                (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((Module.finBasis ℝ E) l)))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k)))
          - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                  ![v 0,
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis l)),
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k))] *
                g₁.inner x
                  (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) l))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) k)))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
          - unitModel (I := I) (M := M) g₀ 3 D x
              ![v 0, v 1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
          - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                  ![cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis l)),
                    v 1,
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k))] *
                g₁.inner x
                  (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) k)))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((Module.finBasis ℝ E) l)))
          - (∑ k : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                ![cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))),
                  (Module.finBasis ℝ E) k])
          - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                  ![cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis l)),
                    v 1,
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k))] *
                g₁.inner x
                  (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) l)))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((Module.finBasis ℝ E) k))))
      + ((∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            unitModel (I := I) (M := M) g₀ 3 D x
                ![v 1,
                  cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis l)),
                  cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k))] *
              g₁.inner x
                (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((Module.finBasis ℝ E) l)))
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((Module.finBasis ℝ E) k)))
          - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                  ![v 1,
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis l)),
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k))] *
                g₁.inner x
                  (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) l))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) k)))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
          - unitModel (I := I) (M := M) g₀ 3 D x
              ![v 1, v 0,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x)]
          - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                  ![cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis l)),
                    v 0,
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k))] *
                g₁.inner x
                  (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) k)))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((Module.finBasis ℝ E) l)))
          - (∑ k : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                ![cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))),
                  (Module.finBasis ℝ E) k])
          - (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              unitModel (I := I) (M := M) g₀ 3 D x
                  ![cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis l)),
                    v 0,
                    cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k))] *
                g₁.inner x
                  (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((Module.finBasis ℝ E) l)))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((Module.finBasis ℝ E) k))))
      + ∑ k : Fin (Module.finrank ℝ E),
          unitModel (I := I) (M := M) g₀ 3 D x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))),
              cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)),
              (Module.finBasis ℝ E) k] := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 3 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
          D.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 3 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
          D.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieFirstOrderCoeff_toSection]
  rw [show (show Tensor0SBundle.Tensor0SSpace 3 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (show Tensor0SBundle.TensorRSSpace 3 2 I x from
          deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x))
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
          D.toSection x) (unitTensor (I := I) (M := M) x)) =
      deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
          D.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieFirstOrderFib]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    Tensor0SSpace.toModel_add]
  rw [deTurckLieFirstOrder_interiorProduct_eval, deTurckLieFirstOrderCoreFib_toModel_eval',
    deTurckLieFirstOrder_swapCore_eval, deTurckLieFirstOrderCoreFib_toModel_eval,
    deTurckLieFirstOrder_koszulZero_eval]
  simp only [unitModel]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCoeffField_apply_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
          (deTurckLieCoeffField (I := I) (M := M) g₀ g₁ g_bg) W) x v =
      (- ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          unitModel (I := I) (M := M) g₀ 2 W x
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
                (if j = 0 then smoothOrthoFrame (I := I) g₁ x a x
                  else smoothOrthoFrame (I := I) g₁ x b x)) *
            (g₁.inner x
                (deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
                  (smoothExtensionTangent (I := I) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x a x))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)) x)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
              + g₁.inner x
                (deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
                  (smoothExtensionTangent (I := I) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x a x))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)) x)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))
        + (unitModel (I := I) (M := M) g₀ 2 W x
              (fun j => if j = 0 then
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (deTurckVFCovDeriv (I := I) g₁ g_bg
                    (smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) x)
                else v 1)
            + unitModel (I := I) (M := M) g₀ 2 W x
              (fun j => if j = 0 then v 0
                else tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (deTurckVFCovDeriv (I := I) g₁ g_bg
                    (smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))) x))) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 2 I x from
          (deTurckLieCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I x from W.toSection x))
        (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 2 I x from
          (deTurckLieCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I x from W.toSection x)
            (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieCoeffField_toSection]
  rw [show (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 2 I x from
          (show Tensor0SBundle.TensorRSSpace 2 2 I x from
            Tensor0SBundle.TensorRSSpace.ofCLM (deTurckLieFib (I := I) g₁ g_bg x)))
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I x from W.toSection x)
            (unitTensor (I := I) (M := M) x)) =
      deTurckLieFib (I := I) g₁ g_bg x
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I x from W.toSection x)
            (unitTensor (I := I) (M := M) x)) from rfl]
  set D : Tensor0SBundle.Tensor0SSpace 2 I x :=
    (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
      Tensor0SBundle.Tensor0SSpace 2 I x from W.toSection x)
        (unitTensor (I := I) (M := M) x)
  rw [deTurckLieFib, add_apply, Tensor0SSpace.toModel_add]
  change Tensor0SSpace.toModel
      (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x D) v +
    Tensor0SSpace.toModel
      (deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x D) v = _
  congr 1
  · rw [connectionDifferenceCovDerivBiContrFib,
      deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel, neg_one_mul]
    refine congrArg (fun t => -t) ?_
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend,
      deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend, mul_comm]
    congr 1
    rw [unitModel]
    congr 1
    funext j
    fin_cases j <;> simp
  · rw [deTurckLieCovariantDerivativeInsertionFib_toModel]
    rw [tangentLinearMapToModel_apply, tangentLinearMapToModel_apply,
      deTurckVectorFieldCovariantDerivativeEndomorphism_apply,
      deTurckVectorFieldCovariantDerivativeEndomorphism_apply]
    congr 1
    · rw [unitModel]
      congr 1
      funext j
      fin_cases j <;> simp
    · rw [unitModel]
      congr 1
      funext j
      fin_cases j <;> simp

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieConnectionDifferenceDerivCoeffField_apply_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
          (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg) W) x v =
      - ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          unitModel (I := I) (M := M) g₀ 2 W x
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
                (if j = 0 then smoothOrthoFrame (I := I) g₁ x a x
                  else smoothOrthoFrame (I := I) g₁ x b x)) *
            (g₁.inner x
                (deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
                  (smoothExtensionTangent (I := I) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x a x))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)) x)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
              + g₁.inner x
                (deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
                  (smoothExtensionTangent (I := I) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x a x))
                  (smoothExtensionTangent (I := I) x (smoothOrthoFrame (I := I) g₁ x b x)) x)
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieConnectionDifferenceDerivCoeffField_toSection]
  rw [show (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from
          Tensor0SBundle.TensorRSSpace.ofCLM (connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x)))
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) =
      connectionDifferenceCovDerivBiContrFib (I := I) g₁ g_bg x
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [connectionDifferenceCovDerivBiContrFib, deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel, neg_one_mul]
  refine congrArg (fun t => -t) ?_
  refine Finset.sum_congr rfl (fun a _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend, deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend, mul_comm]
  congr 1
  rw [unitModel]
  congr 1
  funext j
  fin_cases j <;> simp

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeInsertionField_apply_eq (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
          (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg) W) x v =
      unitModel (I := I) (M := M) g₀ 2 W x
          (fun j => if j = 0 then
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (deTurckVFCovDeriv (I := I) g₁ g_bg
                (smoothExtensionTangent (I := I) x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) x)
            else v 1)
        + unitModel (I := I) (M := M) g₀ 2 W x
          (fun j => if j = 0 then v 0
            else tangentSpaceModelContinuousLinearEquiv (I := I) x
              (deTurckVFCovDeriv (I := I) g₁ g_bg
                (smoothExtensionTangent (I := I) x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))) x)) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieCovariantDerivativeInsertionField_toSection]
  rw [show (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from
          Tensor0SBundle.TensorRSSpace.ofCLM (deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x)))
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) =
      deTurckLieCovariantDerivativeInsertionFib (I := I) g₁ g_bg x
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [deTurckLieCovariantDerivativeInsertionFib_toModel]
  rw [tangentLinearMapToModel_apply, tangentLinearMapToModel_apply,
    deTurckVectorFieldCovariantDerivativeEndomorphism_apply,
    deTurckVectorFieldCovariantDerivativeEndomorphism_apply]
  congr 1
  · rw [unitModel]
    congr 1
    funext j
    fin_cases j <;> simp
  · rw [unitModel]
    congr 1
    funext j
    fin_cases j <;> simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma christoffelCorrection_chartModelBasis_pair_self
    (g : SmoothRiemannianMetric I M) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    christoffelCorrection (I := I) g x x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) =
      ∑ m : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g x i j m (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m := by
  classical
  rw [christoffelCorrection_apply,
    trivToE_self_apply (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
        Finsupp.single_eq_same, one_mul, one_mul]
    · intro j' _ hj'
      refine Finset.sum_eq_zero (fun m _ => ?_)
      rw [Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul,
        Finsupp.single_apply, ite_eq_right (Ne.symm hj'), zero_mul, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero (fun j' _ => Finset.sum_eq_zero (fun m _ => ?_))
    rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hi'), zero_mul, zero_mul,
      zero_smul]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma leviCivita_toFun_chartBasis_eval_of_localComponents
    (g₁ : SmoothRiemannianMetric I M) (x : M)
    (σ : Π b : M, TangentSpace I b)
    (c : Fin (Module.finrank ℝ E) → E → ℝ)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b (σ b)) x)
    (hc : ∀ p : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (c p) (extChartAt I x x))
    (hloc : ∀ b ∈ chartLeviCivitaGoodSet (I := I) x,
      σ b = ∑ p : Fin (Module.finrank ℝ E),
        c p (extChartAt I x b) • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p b)
    (i : Fin (Module.finrank ℝ E)) :
    (LeviCivita (I := I) g₁).toFun σ x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) =
      ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (c p) (extChartAt I x x) +
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g₁ x i m p (extChartAt I x x) *
              c m (extChartAt I x x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p x := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hy0_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx_good
  have hreprY : ∀ jj : Fin (Module.finrank ℝ E),
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (∑ m : Fin (Module.finrank ℝ E),
        c m (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)) jj = c jj (extChartAt I x x) := by
    intro jj
    rw [Module.Basis.repr_sum_self]
  have hσx : σ x = ∑ m : Fin (Module.finrank ℝ E),
      c m (extChartAt I x x) • DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x m := by
    rw [hloc x hx_good]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [chartBasisVecFiber_self (I := I) x m]
  have hrepr_x : chartESectionRepr (I := I) x σ x =
      ∑ m : Fin (Module.finrank ℝ E),
        c m (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m := by
    rw [chartE_section_repr_eq_trivToE, trivToE_self_apply (I := I) x (σ x), hσx,
      map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_smul, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hev : (chartESectionRepr (I := I) x σ ∘ (extChartAt I x).symm) =ᶠ[𝓝 (extChartAt I x x)]
      fun y : E => ∑ p : Fin (Module.finrank ℝ E), c p y • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
    have hopen : IsOpen (interior ((extChartAt I x).target : Set E) ∩
        (extChartAt I x).symm ⁻¹' chartLeviCivitaGoodSet (I := I) x) :=
      ContinuousOn.isOpen_inter_preimage
        ((continuousOn_extChartAt_symm x).mono interior_subset)
        isOpen_interior (chartLeviCivitaGoodSet_isOpen (I := I) x)
    have hmem : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) ∩
        (extChartAt I x).symm ⁻¹' chartLeviCivitaGoodSet (I := I) x := by
      refine ⟨hy0_int, ?_⟩
      change (extChartAt I x).symm (extChartAt I x x) ∈ chartLeviCivitaGoodSet (I := I) x
      rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
      exact hx_good
    filter_upwards [hopen.mem_nhds hmem] with y hy
    obtain ⟨hy_int, hy_pre⟩ := hy
    have hb_good : (extChartAt I x).symm y ∈ chartLeviCivitaGoodSet (I := I) x := hy_pre
    have hb_base : (extChartAt I x).symm y ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
      chartLeviCivitaGoodSet_mem_baseSet (I := I) hb_good
    have hby : extChartAt I x ((extChartAt I x).symm y) = y :=
      (extChartAt I x).right_inv (interior_subset hy_int)
    change chartESectionRepr (I := I) x σ ((extChartAt I x).symm y) =
      ∑ p : Fin (Module.finrank ℝ E), c p y • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p
    rw [chartE_section_repr_eq_trivToE, hloc _ hb_good, hby, map_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [ContinuousLinearMap.map_smul]
    congr 1
    change trivToE (I := I) x ((extChartAt I x).symm y)
        (trivFromE (I := I) x ((extChartAt I x).symm y) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)) =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p
    exact trivToE_trivFromE (I := I) x hb_base ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)
  have hfder : fderiv ℝ (chartESectionRepr (I := I) x σ ∘ (extChartAt I x).symm)
      (extChartAt I x x) ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) =
      ∑ p : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (c p) (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
    rw [hev.fderiv_eq]
    have hhas : HasFDerivAt
        (fun y : E => ∑ p : Fin (Module.finrank ℝ E), c p y • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)
        (∑ p : Fin (Module.finrank ℝ E),
          (fderiv ℝ (c p) (extChartAt I x x)).smulRight ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p))
        (extChartAt I x x) :=
      HasFDerivAt.fun_sum (fun p _ =>
        ((hc p).hasFDerivAt.smul_const ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p)))
    rw [hhas.fderiv, sum_apply]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [ContinuousLinearMap.smulRight_apply]
    rfl
  have hchris : christoffelCorrection (I := I) g₁ x x
      (∑ m : Fin (Module.finrank ℝ E),
        c m (extChartAt I x x) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m)
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) =
      ∑ p : Fin (Module.finrank ℝ E),
        (∑ m : Fin (Module.finrank ℝ E),
          chartChristoffel (I := I) g₁ x i m p (extChartAt I x x) *
            c m (extChartAt I x x)) • (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
    rw [christoffelCorrection_apply,
      trivToE_self_apply (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Module.Basis.repr_self, Finsupp.single_eq_same, one_mul, hreprY m, mul_comm]
    · intro i' _ hi'
      refine Finset.sum_eq_zero (fun j' _ => Finset.sum_eq_zero (fun p _ => ?_))
      rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hi'), zero_mul,
        zero_mul, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [LeviCivita_chart_apply (I := I) g₁ x hx_good hσ (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
    chartLeviCivita_apply (I := I) g₁ x σ hx_good (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
    trivToE_self_apply (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
    hrepr_x, hchris,
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply, ContinuousLinearEquiv.apply_symm_apply,
    hfder,
    ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [chartBasisVecFiber_self (I := I) x p, map_add, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, trivFromE_self_apply (I := I) x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p),
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply, ← add_smul]

open DifferentialGeometry.RicciFlow.DeTurck.DeTurckLinearization in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeW_chartBasis_eq (g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (i : Fin (Module.finrank ℝ E)) :
    deTurckVFCovDeriv (I := I) g₁ g_bg
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)) x =
      ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y => chartDeTurckVFComp (I := I) g₁ g_bg x p y) (extChartAt I x x) +
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g₁ x i m p (extChartAt I x x) *
              chartDeTurckVFComp (I := I) g₁ g_bg x m (extChartAt I x x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p x := by
  classical
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hy0_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx_good
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b
        ((RicciFlow.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) b)) x :=
    (RicciFlow.DeTurck.deTurckVF (I := I) g₁ g_bg).mdifferentiableAt
  rw [deTurckVFCovDeriv, smoothExtensionTangent_eq]
  exact leviCivita_toFun_chartBasis_eval_of_localComponents (I := I) g₁ x
    (fun b : M => (RicciFlow.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) b)
    (fun p y => chartDeTurckVFComp (I := I) g₁ g_bg x p y)
    hσ
    (fun p => chartDeTurckVFComp_differentiableAt_interior (I := I) g₁ g_bg x p hy0_int)
    (fun b hb => RicciFlow.DeTurck.deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) g₁ g_bg x hb)
    i

private lemma linear_sum_chart_expansion_local
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {α β : Type*} [Fintype α] [Fintype β]
    (F : V →L[ℝ] W) (c : α → ℝ) (b : α → V)
    (d : α → β → ℝ) (w : β → W)
    (h : ∀ m, F (b m) = ∑ p, d m p • w p) :
    F (∑ m, c m • b m) = ∑ p, (∑ m, c m * d m p) • w p := by
  classical
  calc
    F (∑ m, c m • b m) = ∑ m, c m • F (b m) := by
      simp only [map_sum, map_smul]
    _ = ∑ m, ∑ p, (c m * d m p) • w p := by
      simp only [h, Finset.smul_sum, smul_smul]
    _ = ∑ p, ∑ m, (c m * d m p) • w p := Finset.sum_comm
    _ = ∑ p, (∑ m, c m * d m p) • w p := by
      simp only [Finset.sum_smul]

private lemma sum_sub_coefficients_local
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Type*} [Fintype α]
    (a b c : α → ℝ) (v : α → V) :
    (∑ p, a p • v p) - (∑ p, b p • v p) - (∑ p, c p • v p) =
      ∑ p, (a p - b p - c p) • v p := by
  classical
  simp only [← Finset.sum_sub_distrib, sub_smul]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeA_chartBasis_eq (g₁ g_bg : SmoothRiemannianMetric I M)
    (x : M) (i j k : Fin (Module.finrank ℝ E)) :
    deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x j))
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)) x =
      ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y => chartChristoffel (I := I) g₁ x k j p y -
              chartChristoffel (I := I) g_bg x k j p y) (extChartAt I x x) +
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g₁ x i m p (extChartAt I x x) *
              (chartChristoffel (I := I) g₁ x k j m (extChartAt I x x) -
                chartChristoffel (I := I) g_bg x k j m (extChartAt I x x)) -
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g₁ x i j m (extChartAt I x x) *
              (chartChristoffel (I := I) g₁ x k m p (extChartAt I x x) -
                chartChristoffel (I := I) g_bg x k m p (extChartAt I x x)) -
          ∑ m : Fin (Module.finrank ℝ E),
            chartChristoffel (I := I) g₁ x i k m (extChartAt I x x) *
              (chartChristoffel (I := I) g₁ x m j p (extChartAt I x x) -
                chartChristoffel (I := I) g_bg x m j p (extChartAt I x x))) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x p x := by
  classical
  let y0 : E := extChartAt I x x
  let basisAt (a : Fin (Module.finrank ℝ E)) : TangentSpace I x :=
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x a
  let basisField (a : Fin (Module.finrank ℝ E)) (b : M) : TangentSpace I b :=
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x a b
  let Γ (a b p : Fin (Module.finrank ℝ E)) : ℝ :=
    chartChristoffel (I := I) g₁ x a b p y0
  let Δ (a b p : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
    chartChristoffel (I := I) g₁ x a b p y - chartChristoffel (I := I) g_bg x a b p y
  let A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
    RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg x
  have hx_good : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx_good
  have hy0_int : y0 ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx_good
  have hΓ : ∀ (g : SmoothRiemannianMetric I M) (a b d : Fin (Module.finrank ℝ E)),
      DifferentiableAt ℝ (chartChristoffel (I := I) g x a b d) y0 := by
    intro g a b d
    exact ((chartChristoffel_contDiffOn_interior (I := I) g x a b d).contDiffAt
      (isOpen_interior.mem_nhds hy0_int)).differentiableAt (by simp)
  have hYm : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b
        (basisField j b)) x :=
    RicciFlow.DeTurck.chartBasisVecFiber_mdifferentiableAt (I := I) x j hx_base
  have hZm : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b
        (basisField k b)) x :=
    RicciFlow.DeTurck.chartBasisVecFiber_mdifferentiableAt (I := I) x k hx_base
  have hσA : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b
        (RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg b (basisField j b)
          (basisField k b))) x :=
    connectionDifference_pairing_mdiffAt (I := I) g₁ g_bg hYm hZm
  have hswap : deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
      (smoothExtensionTangent (I := I) x (basisAt i))
      (smoothExtensionTangent (I := I) x (basisAt j))
      (smoothExtensionTangent (I := I) x (basisAt k)) x =
      deTurckConnectionDifferenceCovDeriv (I := I) g₁ g_bg
        (smoothExtensionTangent (I := I) x (basisAt i))
        (fun b => basisField j b)
        (fun b => basisField k b) x := by
    have h1 := deTurckLieConnectionDifferenceDerivativeCovKernel_apply_extend (I := I) g₁ g_bg x
      (basisAt i) (basisAt j)
      (basisAt k)
    have h2 := deTurckLieConnectionDifferenceDerivativeCovKernel_apply_field (I := I) g₁ g_bg x
      (basisAt i)
      (fun b => basisField j b)
      (fun b => basisField k b) hYm hZm
    exact h1.symm.trans (by simpa only [basisField, chartBasisVecFiber_self] using h2)
  have hterm1 : (LeviCivita (I := I) g₁).toFun
      (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg b
        (basisField j b) (basisField k b)) x
      (basisAt i) =
      ∑ p : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
            (fun y => Δ k j p y) y0 +
          ∑ m : Fin (Module.finrank ℝ E),
            Γ i m p *
              (Δ k j m y0)) •
          basisField p x :=
    leviCivita_toFun_chartBasis_eval_of_localComponents (I := I) g₁ x
      (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg b
        (basisField j b) (basisField k b))
      (fun p y => Δ k j p y)
      hσA
      (fun p => (hΓ g₁ k j p).fun_sub (hΓ g_bg k j p))
      (fun b hb => RicciFlow.DeTurck.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g_bg x hb j k)
      i
  have hLC : ∀ a : Fin (Module.finrank ℝ E), (LeviCivita (I := I) g₁).toFun
      (fun b => basisField a b) x
        (basisAt i) =
      ∑ m : Fin (Module.finrank ℝ E),
        Γ i a m •
          basisField m x := by
    intro a
    rw [RicciFlow.DeTurck.LeviCivita_chartBasisVecFiber_eq (I := I) g₁ x hx_good a
      (basisAt i)]
    rw [christoffelCorrection_chartModelBasis_pair_self (I := I) g₁ x i a, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    dsimp only [basisField, Γ, y0]
    rw [chartBasisVecFiber_self (I := I) x m, ContinuousLinearMap.map_smul,
      trivFromE_self_apply (I := I) x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m),
      DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_apply]
  have hterm2 : A
      ((LeviCivita (I := I) g₁).toFun
        (fun b => basisField j b) x
          (basisAt i))
      (basisField k x) =
      ∑ p : Fin (Module.finrank ℝ E),
        (∑ m : Fin (Module.finrank ℝ E),
          Γ i j m *
            (Δ k m p y0)) •
        basisField p x := by
    refine (congrArg (fun v : TangentSpace I x =>
      A v
        (basisField k x))
      (hLC j)).trans ?_
    exact linear_sum_chart_expansion_local
      (A.flip
        (basisField k x))
      (fun m => Γ i j m)
      (fun m => basisField m x)
      (fun m p => Δ k m p y0)
      (fun p => basisField p x)
      (fun m => RicciFlow.DeTurck.connectionDifference_chartBasis_pair_eq_sum
        (I := I) g₁ g_bg x hx_good m k)
  have hterm3 : A
      (basisField j x)
      ((LeviCivita (I := I) g₁).toFun
        (fun b => basisField k b) x
          (basisAt i)) =
      ∑ p : Fin (Module.finrank ℝ E),
        (∑ m : Fin (Module.finrank ℝ E),
          Γ i k m *
            (Δ m j p y0)) •
        basisField p x := by
    refine (congrArg (fun v : TangentSpace I x =>
      A
        (basisField j x) v)
      (hLC k)).trans ?_
    exact linear_sum_chart_expansion_local
      (A
        (basisField j x))
      (fun m => Γ i k m)
      (fun m => basisField m x)
      (fun m p => Δ m j p y0)
      (fun p => basisField p x)
      (fun m => RicciFlow.DeTurck.connectionDifference_chartBasis_pair_eq_sum
        (I := I) g₁ g_bg x hx_good j m)
  refine hswap.trans ?_
  have hXeq : smoothExtensionTangent (I := I) x
      (basisAt i) x = basisAt i :=
    smoothExtensionTangent_eq (I := I) x (basisAt i)
  change (LeviCivita (I := I) g₁).toFun
      (fun b : M => RicciFlow.DeTurck.connectionDifference (I := I) g₁ g_bg b
        (basisField j b) (basisField k b)) x
      (smoothExtensionTangent (I := I) x (basisAt i) x)
    - A
        ((LeviCivita (I := I) g₁).toFun
          (fun b => basisField j b) x
          (smoothExtensionTangent (I := I) x (basisAt i) x))
        (basisField k x)
    - A (basisField j x)
        ((LeviCivita (I := I) g₁).toFun
          (fun b => basisField k b) x
          (smoothExtensionTangent (I := I) x (basisAt i) x)) = _
  rw [hXeq]
  refine (congrArg₂ (fun u v : TangentSpace I x => u - v)
    (congrArg₂ (fun u v : TangentSpace I x => u - v) hterm1 hterm2) hterm3).trans ?_
  exact sum_sub_coefficients_local _ _ _ _

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
