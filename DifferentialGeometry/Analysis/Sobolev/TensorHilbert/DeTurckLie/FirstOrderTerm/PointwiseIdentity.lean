module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.BackgroundCoefficientBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieCoefficientApplication
public import DifferentialGeometry.Geometry.Operator.Tensor.FrameComparison

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath convexPerturbation
  convexPerturbation_gFibreOpBound metricPerturbationPath_inner_of_mem Icc_subset_metricPerturbationPathDomain)
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism (g0FlatCLM metricComparisonDifferenceEndomorphism)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert (metricComparisonEndomorphism metricComparisonEndomorphism_apply metricComparisonEndomorphism_eq_diff_add_id)
open DifferentialGeometry.Geometry.Metric (cotangentToDual_g0FlatCLM inverseMetricSharpFib_g0FlatCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Geometry.Operator (chartInvGramMatrix)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_omega_eval (g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    om (fun _ : Fin 1 => w) =
      g₁.inner x (inverseMetricSharpFib (I := I) g₁ x om) w := by
  rw [inverseMetricSharpFib_inner (I := I) g₁ x om w, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_backgroundCoefficient_apply (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x) om) YZ =
      g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x (YZ 1)
          (inverseMetricSharpFib (I := I) g₁ x om)) (YZ 0) := by
  classical
  have hdef : deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
        (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
          (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)))
        (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁) := rfl
  rw [hdef, OperatorField.operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
      (Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g₀ g₁).toSection x) om =
      g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om) from rfl]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      (Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 1
        (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg))).toSection x)
      (g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om)) =
      DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 x
        (inverseMetricSharpFib (I := I) g₀ x
          (g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om)))
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
    rw [Tensor.cometricRaiseSlot0Field_toSection]
    rw [Tensor.cometricRaiseSlot0Fib_clm_apply]]
  rw [DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM]
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₁ x om with hu
  set Xfib : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
        (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) with hXfib
  have happ : (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 x u Xfib) YZ =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 x u Xfib)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ j)) := by
    rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]
  rw [happ, interiorProduct_toModel_eval_deTurckLieConnectionDifferenceDerivative]
  have hXmodel : Tensor0SSpace.toModel Xfib =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (domDomCongrSection (I := I) g₀ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
          (deTurckLieFirstOrderBackgroundLoweredConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)) x := rfl
  rw [hXmodel, domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply,
    lieFirstOrder_kappa_unitModel_apply]
  rfl

private def deTurckLieFirstOrderBackgroundCoefficientKernel (g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) : TangentSpace I x :=
  cometricLmodel (I := I) g₁ x
    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      (show E →L[ℝ] ℝ from
        (g₁.inner x v).comp (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x w)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrderBackgroundCoefficientKernel_inner (g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    g₁.inner x (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x v w) u =
      g₁.inner x v (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x w u) := by
  rw [deTurckLieFirstOrderBackgroundCoefficientKernel, DifferentialGeometry.Geometry.Metric.Contraction.cometricLmodel_covectorOfCLM_inner]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_psiB_hPsi (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg).toSection x) om) YZ =
      om (fun _ : Fin 1 => deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (YZ 0) (YZ 1)) := by
  rw [lieFirstOrder_backgroundCoefficient_apply, lieFirstOrder_omega_eval (I := I) g₁ x om]
  rw [g₁.symm x (inverseMetricSharpFib (I := I) g₁ x om)
    (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (YZ 0) (YZ 1))]
  rw [deTurckLieFirstOrderBackgroundCoefficientKernel_inner]
  exact g₁.symm x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x (YZ 1)
      (inverseMetricSharpFib (I := I) g₁ x om)) (YZ 0)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private lemma deTurckLieFirstOrderBackgroundCoefficientKernel_inner_neg (g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (v w u : TangentSpace I x) :
    g₁.inner x (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x v w) u =
      -(g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x w u) v) := by
  rw [deTurckLieFirstOrderBackgroundCoefficientKernel_inner]
  rw [g₁.symm x v (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x w u)]
  rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g_bg g₁ x w u =
      -DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x w u from
    lieFirstOrder_connectionDifference_antisymm (I := I) (M := M) g_bg g₁ x w u]
  rw [map_neg (g₁.inner x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x w u)]
  rw [neg_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_cometric_collapse_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) :
    ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) •
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x w := by
  have h := congrArg (tangentSpaceModelContinuousLinearEquiv (I := I) x)
    (lieFirstOrder_cometric_collapse (I := I) g₁ x w)
  change tangentSpaceModelContinuousLinearEquiv (I := I) x
      (∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x w
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              ((Module.finBasis ℝ E) k)) •
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x w at h
  simpa only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply] using h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_slot2_collapse (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (c₀ c₁ : E) (X : TangentSpace I x) :
    Tensor0SSpace.toModel D
        ![c₀, c₁, tangentSpaceModelContinuousLinearEquiv (I := I) x X] =
      ∑ j : Fin (Module.finrank ℝ E),
        g₁.inner x X ((Module.finBasis ℝ E) j) *
          Tensor0SSpace.toModel D
            ![c₀, c₁,
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis j))] := by
  classical
  have hupd : ∀ z : E, (![c₀, c₁, z] : Fin 3 → E) =
      Function.update ![c₀, c₁, (0 : E)] 2 z := by
    intro z
    funext i
    fin_cases i <;> simp [Function.update]
  have hstep1 : Tensor0SSpace.toModel D
      ![c₀, c₁, tangentSpaceModelContinuousLinearEquiv (I := I) x X] =
      Tensor0SSpace.toModel D (Function.update ![c₀, c₁, (0 : E)] 2
        (∑ j : Fin (Module.finrank ℝ E),
          g₁.inner x X
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) j)) •
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j)))) := by
    refine Eq.trans (congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
      (hupd (tangentSpaceModelContinuousLinearEquiv (I := I) x X))) ?_
    exact congrArg
      (fun z : E =>
        Tensor0SSpace.toModel D (Function.update ![c₀, c₁, (0 : E)] 2 z))
      (lieFirstOrder_cometric_collapse_toModel (I := I) g₁ x X).symm
  rw [hstep1]
  have hms := ((Tensor0SSpace.toModel D).toMultilinearMap).map_update_sum
    (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) (i := (2 : Fin 3))
    (g := fun j : Fin (Module.finrank ℝ E) =>
      g₁.inner x X
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) j)) •
        cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis j)))
    (m := ![c₀, c₁, (0 : E)])
  simp only [ContinuousMultilinearMap.coe_coe] at hms
  rw [hms]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Tensor0SSpace.toModel D).map_update_smul ![c₀, c₁, (0 : E)] 2
    (g₁.inner x X
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) j)))
    (cometricLmodel (I := I) g₁ x
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis j)))]
  rw [smul_eq_mul]
  refine congrArg (fun r : ℝ => g₁.inner x X
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) j)) * r) ?_
  exact congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
    (hupd (cometricLmodel (I := I) g₁ x
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis j)))).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_slot0_collapse (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (c₁ c₂ : E) (X : TangentSpace I x) :
    Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x X, c₁, c₂] =
      ∑ j : Fin (Module.finrank ℝ E),
        g₁.inner x X ((Module.finBasis ℝ E) j) *
          Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis j)),
              c₁, c₂] := by
  classical
  have hupd : ∀ z : E, (![z, c₁, c₂] : Fin 3 → E) =
      Function.update ![(0 : E), c₁, c₂] 0 z := by
    intro z
    funext i
    fin_cases i <;> simp [Function.update]
  have hstep1 : Tensor0SSpace.toModel D
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x X, c₁, c₂] =
      Tensor0SSpace.toModel D (Function.update ![(0 : E), c₁, c₂] 0
        (∑ j : Fin (Module.finrank ℝ E),
          g₁.inner x X
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((Module.finBasis ℝ E) j)) •
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j)))) := by
    refine Eq.trans (congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
      (hupd (tangentSpaceModelContinuousLinearEquiv (I := I) x X))) ?_
    exact congrArg
      (fun z : E =>
        Tensor0SSpace.toModel D (Function.update ![(0 : E), c₁, c₂] 0 z))
      (lieFirstOrder_cometric_collapse_toModel (I := I) g₁ x X).symm
  rw [hstep1]
  have hms := ((Tensor0SSpace.toModel D).toMultilinearMap).map_update_sum
    (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) (i := (0 : Fin 3))
    (g := fun j : Fin (Module.finrank ℝ E) =>
      g₁.inner x X
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) j)) •
        cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis j)))
    (m := ![(0 : E), c₁, c₂])
  simp only [ContinuousMultilinearMap.coe_coe] at hms
  rw [hms]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Tensor0SSpace.toModel D).map_update_smul ![(0 : E), c₁, c₂] 0
    (g₁.inner x X
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) j)))
    (cometricLmodel (I := I) g₁ x
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis j)))]
  rw [smul_eq_mul]
  refine congrArg (fun r : ℝ => g₁.inner x X
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) j)) * r) ?_
  exact congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
    (hupd (cometricLmodel (I := I) g₁ x
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis j)))).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lieFirstOrder_cometricTrace_eq_chartInvGram (g₁ : SmoothRiemannianMetric I M) (x : M)
    (F : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E),
        F (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k l •
          F ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l) ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
  exact DifferentialGeometry.Geometry.Operator.Tensor.cometricBasis_trace_eq_chartInvGram
    (I := I) (M := M) g₁ x F

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieFirstOrder_deTurckVF_cometric_trace (g₁ gB : SmoothRiemannianMetric I M) (x : M) :
    (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
          (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) : TangentSpace I x)) =
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB :
        Π y : M, TangentSpace I y) x := by
  classical
  refine DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.eq_of_inner_eq (I := I) g₁ (fun u => ?_)
  let CD : E →L[ℝ] E →L[ℝ] E :=
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x :
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
  let A : E →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ
        (show E →L[ℝ] ℝ from (g₁.inner x u : TangentSpace I x →L[ℝ] ℝ))).comp CD
  have hAapp : ∀ v w : E,
      A v w = g₁.inner x (show TangentSpace I x from CD v w) u := by
    intro v w
    exact (g₁.symm x (show TangentSpace I x from CD v w) u).symm
  have h1 : g₁.inner x
      (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
          (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) : TangentSpace I x)) u =
      ∑ k : Fin (Module.finrank ℝ E),
        A (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) := by
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [g₁.symm x _ u]
    rfl
  rw [h1, DifferentialGeometry.Geometry.Operator.Tensor.cometricBasis_trace_eq_chartInvGram
    (I := I) (M := M) g₁ x A]
  simp only [smul_eq_mul]
  have hCDsym : ∀ v w : E,
      (show TangentSpace I x from CD v w) =
        (show TangentSpace I x from CD w v) := by
    intro v w
    exact DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) g₁ gB x v w
  have hsym : ∀ v w : E, A v w = A w v := by
    intro v w
    calc A v w = g₁.inner x (show TangentSpace I x from CD v w) u := hAapp v w
      _ = g₁.inner x (show TangentSpace I x from CD w v) u := by rw [hCDsym v w]
      _ = A w v := (hAapp w v).symm
  have hcent : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x k :
        TangentSpace I x) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k : TangentSpace I x) := by
    intro k
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis_apply,
      DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_symm_apply]
  have hchart : (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k l *
          A ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k l *
          A (show E from DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x k)
            (show E from DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x l) := by
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [hcent k, hcent l, hsym]
  rw [hchart]
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr, hsum⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.exists_tangent_orthonormalBasis_with_norm_sum
      (I := I) (M := M) g₁ x
  subst hn
  rw [show (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g₁ x x k l *
          A (show E from DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x k)
            (show E from DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x l)) =
      ∑ i : Fin (Module.finrank ℝ E), A (e i) (e i) from
    (DifferentialGeometry.Geometry.Curvature.orthonormal_basis_bilin_trace
      (I := I) (M := M) g₁ (x := x)
      (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) e horth).symm]
  rw [DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.deTurckVF_eq_orthonormal_trace (I := I) g₁ gB x e horth]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact hAapp (show E from e i) (show E from e i)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieFirstOrder_slot2_vf_trace (g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (c₀ c₁ : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![c₀, c₁,
            (show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ((Module.finBasis ℝ E) k) : TangentSpace I x))]) =
      Tensor0SSpace.toModel D
        ![c₀, c₁,
          (show E from
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Π y : M, TangentSpace I y) x))] := by
  classical
  have hupd : ∀ z : E, (![c₀, c₁, z] : Fin 3 → E) =
      Function.update ![c₀, c₁, (0 : E)] 2 z := by
    intro z
    funext i
    fin_cases i <;> simp [Function.update]
  have hms := ((Tensor0SSpace.toModel D).toMultilinearMap).map_update_sum
    (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) (i := (2 : Fin 3))
    (g := fun k : Fin (Module.finrank ℝ E) =>
      (show E from
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
          (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) : TangentSpace I x)))
    (m := ![c₀, c₁, (0 : E)])
  simp only [ContinuousMultilinearMap.coe_coe] at hms
  calc (∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![c₀, c₁,
            (show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ((Module.finBasis ℝ E) k) : TangentSpace I x))])
      = ∑ k : Fin (Module.finrank ℝ E),
          Tensor0SSpace.toModel D
            (Function.update ![c₀, c₁, (0 : E)] 2
              (show E from
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                  (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ((Module.finBasis ℝ E) k) : TangentSpace I x))) :=
        Finset.sum_congr rfl (fun k _ =>
          congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t) (hupd _))
    _ = Tensor0SSpace.toModel D
          (Function.update ![c₀, c₁, (0 : E)] 2
            (show E from
              (∑ k : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                  (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ((Module.finBasis ℝ E) k) : TangentSpace I x) : TangentSpace I x))) :=
        hms.symm
    _ = Tensor0SSpace.toModel D
          (Function.update ![c₀, c₁, (0 : E)] 2
            (show E from
              ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Π y : M, TangentSpace I y) x))) :=
        congrArg
          (fun z : TangentSpace I x =>
            Tensor0SSpace.toModel D
              (Function.update ![c₀, c₁, (0 : E)] 2 (show E from z)))
          (lieFirstOrder_deTurckVF_cometric_trace (I := I) (M := M) g₁ gB x)
    _ = Tensor0SSpace.toModel D
          ![c₀, c₁,
            (show E from
              ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Π y : M, TangentSpace I y) x))] :=
        (congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t) (hupd _)).symm

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma lieFirstOrder_slot0_vf_trace (g₁ gB : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (c₁ c₂ : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![(show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ((Module.finBasis ℝ E) k) : TangentSpace I x)),
            c₁, c₂]) =
      Tensor0SSpace.toModel D
        ![(show E from
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Π y : M, TangentSpace I y) x)),
          c₁, c₂] := by
  classical
  have hupd : ∀ z : E, (![z, c₁, c₂] : Fin 3 → E) =
      Function.update ![(0 : E), c₁, c₂] 0 z := by
    intro z
    funext i
    fin_cases i <;> simp [Function.update]
  have hms := ((Tensor0SSpace.toModel D).toMultilinearMap).map_update_sum
    (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) (i := (0 : Fin 3))
    (g := fun k : Fin (Module.finrank ℝ E) =>
      (show E from
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
          (cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ((Module.finBasis ℝ E) k) : TangentSpace I x)))
    (m := ![(0 : E), c₁, c₂])
  simp only [ContinuousMultilinearMap.coe_coe] at hms
  calc (∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![(show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                (cometricLmodel (I := I) g₁ x
                  (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ((Module.finBasis ℝ E) k) : TangentSpace I x)),
            c₁, c₂])
      = ∑ k : Fin (Module.finrank ℝ E),
          Tensor0SSpace.toModel D
            (Function.update ![(0 : E), c₁, c₂] 0
              (show E from
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                  (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ((Module.finBasis ℝ E) k) : TangentSpace I x))) :=
        Finset.sum_congr rfl (fun k _ =>
          congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t) (hupd _))
    _ = Tensor0SSpace.toModel D
          (Function.update ![(0 : E), c₁, c₂] 0
            (show E from
              (∑ k : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ gB x
                  (cometricLmodel (I := I) g₁ x
                    (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ((Module.finBasis ℝ E) k) : TangentSpace I x) : TangentSpace I x))) :=
        hms.symm
    _ = Tensor0SSpace.toModel D
          (Function.update ![(0 : E), c₁, c₂] 0
            (show E from
              ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Π y : M, TangentSpace I y) x))) :=
        congrArg
          (fun z : TangentSpace I x =>
            Tensor0SSpace.toModel D
              (Function.update ![(0 : E), c₁, c₂] 0 (show E from z)))
          (lieFirstOrder_deTurckVF_cometric_trace (I := I) (M := M) g₁ gB x)
    _ = Tensor0SSpace.toModel D
          ![(show E from
              ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ gB : Π y : M, TangentSpace I y) x)),
            c₁, c₂] :=
        (congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t) (hupd _)).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma lieFirstOrder_neg_double_sum (f : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ) :
    (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), -(f k l)) =
      -∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E), f k l := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_neg_distrib]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p1 (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      Tensor0SSpace.toModel D
        ![(show E from
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg : Π y : M, TangentSpace I y) x)),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)), (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))] := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
    (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g_bg x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x
              (cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              ((Module.finBasis ℝ E) k) : TangentSpace I x)),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)), (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  exact lieFirstOrder_slot0_vf_trace (I := I) (M := M) g₁ g_bg x D
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)) (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p2 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1)
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot2_collapse (I := I) (M := M) g₁ x D
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k)))) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  exact mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p3 (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      -∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x ((Module.finBasis ℝ E) l)
              ((Module.finBasis ℝ E) k)) (m 1) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
    (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
    (fun y u v => deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg y u v) x
    (fun om YZ => lieFirstOrder_psiB_hPsi (I := I) (M := M) g₀ g₁ g_bg x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (show E from
            (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (m 1)
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x
          (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (m 1) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot2_collapse (I := I) (M := M) g₁ x D
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (m 1)
          ((Module.finBasis ℝ E) k)))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      -(Tensor0SSpace.toModel D
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))] *
        g₁.inner x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x ((Module.finBasis ℝ E) k)
            ((Module.finBasis ℝ E) j)) (m 1)))
    (Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by
      rw [deTurckLieFirstOrderBackgroundCoefficientKernel_inner_neg (I := I) (M := M) g₁ g_bg x (m 1)
        ((Module.finBasis ℝ E) k) ((Module.finBasis ℝ E) j)]
      ring))) ?_
  rw [Finset.sum_comm]
  exact lieFirstOrder_neg_double_sum (E := E) _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p4 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)), (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
          (show E from
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x))] := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)), (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
          (show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  exact lieFirstOrder_slot2_vf_trace (I := I) (M := M) g₁ g₀ x D
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)) (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p5 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k))
            ((Module.finBasis ℝ E) l) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0)
              ((Module.finBasis ℝ E) k) : TangentSpace I x)),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j)),
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot0_collapse (I := I) (M := M) g₁ x D
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k)))) ?_
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  exact mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p6 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) (m 1) : TangentSpace I x)),
            ((Module.finBasis ℝ E) k)] := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  exact Finset.sum_congr rfl (fun k _ =>
    congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
      (by funext i; fin_cases i <;> rfl))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p7 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3))
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
          (show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0)
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot2_collapse (I := I) (M := M) g₁ x D
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k)))) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  exact mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p8 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0)
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot2_collapse (I := I) (M := M) g₁ x D
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) ((Module.finBasis ℝ E) k)))) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  exact mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p9 (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
            (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      -∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x ((Module.finBasis ℝ E) l)
              ((Module.finBasis ℝ E) k)) (m 0) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap (Equiv.refl (Fin 3))
    (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
    (fun y u v => deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg y u v) x
    (fun om YZ => lieFirstOrder_psiB_hPsi (I := I) (M := M) g₀ g₁ g_bg x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (show E from
            (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (m 0)
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x
          (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (m 0) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot2_collapse (I := I) (M := M) g₁ x D
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1))
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (deTurckLieFirstOrderBackgroundCoefficientKernel (I := I) (M := M) g₁ g_bg x (m 0)
          ((Module.finBasis ℝ E) k)))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      -(Tensor0SSpace.toModel D
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))] *
        g₁.inner x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg x ((Module.finBasis ℝ E) k)
            ((Module.finBasis ℝ E) j)) (m 0)))
    (Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => by
      rw [deTurckLieFirstOrderBackgroundCoefficientKernel_inner_neg (I := I) (M := M) g₁ g_bg x (m 0)
        ((Module.finBasis ℝ E) k) ((Module.finBasis ℝ E) j)]
      ring))) ?_
  rw [Finset.sum_comm]
  exact lieFirstOrder_neg_double_sum (E := E) _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p10 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)), (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
          (show E from
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π y : M, TangentSpace I y) x))] := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo (Equiv.refl (Fin 3))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)), (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
          (show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
              (cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  exact lieFirstOrder_slot2_vf_trace (I := I) (M := M) g₁ g₀ x D
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)) (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p11 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k))
            ((Module.finBasis ℝ E) l) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![(show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1)
              ((Module.finBasis ℝ E) k) : TangentSpace I x)),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
          cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j)),
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot0_collapse (I := I) (M := M) g₁ x D
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k)))) ?_
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  exact mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p12 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) (m 0) : TangentSpace I x)),
            ((Module.finBasis ℝ E) k)] := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  exact Finset.sum_congr rfl (fun k _ =>
    congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
      (by funext i; fin_cases i <;> rfl))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p13 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis l)),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
              cometricLmodel (I := I) g₁ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k))] *
          g₁.inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) l))
            ((Module.finBasis ℝ E) k) := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123 (Equiv.refl (Fin 3))
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel D
        ![cometricLmodel (I := I) g₁ x
            (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)),
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
          (show E from
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1)
              ((Module.finBasis ℝ E) k) : TangentSpace I x))])
    (Finset.sum_congr rfl (fun k _ =>
      congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
        (by funext i; fin_cases i <;> rfl))) ?_
  refine Eq.trans
    (b := ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k))
          ((Module.finBasis ℝ E) j) *
        Tensor0SSpace.toModel D
          ![cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))])
    (Finset.sum_congr rfl (fun k _ =>
      lieFirstOrder_slot2_collapse (I := I) (M := M) g₁ x D
        (cometricLmodel (I := I) g₁ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 1) ((Module.finBasis ℝ E) k)))) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  exact mul_comm _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lieFirstOrder_match_p14 (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
            (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          ![(show E from
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (m 0) (m 1) : TangentSpace I x)),
            cometricLmodel (I := I) g₁ x
              (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)),
            ((Module.finBasis ℝ E) k)] := by
  classical
  refine (lieFirstOrderPiece_toModel (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
    (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
    (fun y u v => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y u v) x
    (fun om YZ => ConnectionDifference.connectionDifferenceFib_apply_eval (I := I) g₁ g₀ x om YZ) D m).trans ?_
  exact Finset.sum_congr rfl (fun k _ =>
    congrArg (fun t : Fin 3 → E => Tensor0SSpace.toModel D t)
      (by funext i; fin_cases i <;> rfl))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieFirstOrder_coeff_pieces_pointwise (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 3 I x) (m : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 2 I x from
          (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
              (deTurckLieFirstOrderBackgroundConnectionDifference (I := I) (M := M) g₀ g₁ g_bg)
            + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaA (Equiv.refl (Fin 3))
                (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks (Equiv.refl (Fin 3))
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaD TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4))
                Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceSwap13Perm (Equiv.refl (Fin 3))
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))
            + (deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
              (Equiv.refl (Fin 3))
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaASwap
                (Equiv.refl (Fin 3))
                (deTurckLieFirstOrderBackgroundCoefficient (I := I) (M := M) g₀ g₁ g_bg)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ Spectral.ricciQuadraticPermutationCycleZeroThreeOneTwo
                (Equiv.refl (Fin 3))
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieFirstOrderSigmaDSwap TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)
              - deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.fourTraceCyclePerm123
                (Equiv.refl (Fin 3))
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀))
            + deTurckLieTraceCoeffPiece (I := I) (M := M) g₀ g₁ (Equiv.refl (Fin 4)) TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation
                (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D)
        (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) := by
  classical
  change Tensor0SSpace.toModel
    (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x D)
    (fun j : Fin 2 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j)) = _
  conv_lhs =>
    rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderFib]
    simp only [add_apply, ContinuousLinearMap.comp_apply, Tensor0SSpace.toModel_add]
    rw [deTurckLieFirstOrderCoreFib_interiorProduct_eval, deTurckLieFirstOrderCoreFib_toModel_apply_eq,
      deTurckLieFirstOrderCoreFib_swap_eval, deTurckLieFirstOrderCoreFib_toModel_eval_pair,
      deTurckLieKoszulTraceFib_koszulZero_eval]
  conv_rhs =>
    simp only [SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
      add_apply, sub_apply, Tensor0SSpace.toModel_add, Tensor0SSpace.toModel_sub]
  symm
  refine congrArg₂ (fun a b : ℝ => a + b) ?_
    (lieFirstOrder_match_p14 (I := I) (M := M) g₀ g₁ x D m)
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · refine congrArg₂ (fun a b : ℝ => a + b)
      (lieFirstOrder_match_p1 (I := I) (M := M) g₀ g₁ g_bg x D m) ?_
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p7 (I := I) (M := M) g₀ g₁ x D m)
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p6 (I := I) (M := M) g₀ g₁ x D m)
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p5 (I := I) (M := M) g₀ g₁ x D m)
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p4 (I := I) (M := M) g₀ g₁ x D m)
    exact (congrArg₂ (fun a b : ℝ => a + b)
      (lieFirstOrder_match_p2 (I := I) (M := M) g₀ g₁ x D m)
      (lieFirstOrder_match_p3 (I := I) (M := M) g₀ g₁ g_bg x D m)).trans
        (sub_eq_add_neg _ _).symm
  · refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p13 (I := I) (M := M) g₀ g₁ x D m)
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p12 (I := I) (M := M) g₀ g₁ x D m)
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p11 (I := I) (M := M) g₀ g₁ x D m)
    refine congrArg₂ (fun a b : ℝ => a - b) ?_
      (lieFirstOrder_match_p10 (I := I) (M := M) g₀ g₁ x D m)
    exact (congrArg₂ (fun a b : ℝ => a + b)
      (lieFirstOrder_match_p8 (I := I) (M := M) g₀ g₁ x D m)
      (lieFirstOrder_match_p9 (I := I) (M := M) g₀ g₁ g_bg x D m)).trans
        (sub_eq_add_neg _ _).symm

end DifferentialGeometry.Analysis.Sobolev

end
