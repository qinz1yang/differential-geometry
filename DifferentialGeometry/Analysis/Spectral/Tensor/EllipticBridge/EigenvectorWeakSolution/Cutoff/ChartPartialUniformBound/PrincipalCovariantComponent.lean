module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.AbstractChartPullCutoff
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.CovariantComponentBound

@[expose] public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.ChartPartialUniformBound




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def cutoffCovDerivComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y : EuclN =>
    Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (⇑(chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯)) y *
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))

noncomputable def cutoffCovNormSumFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) : M → ℝ :=
  fun b : M =>
    ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
      Real.sqrt
        (∑ i : Fin (Module.finrank ℝ E),
          ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
              (TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma cutoffCovNormSumFun_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) :
    Continuous (cutoffCovNormSumFun (I := I) (M := M) g r s S α) := by
  classical
  set χ : C^∞⟮I, M; ℝ⟯ := chartKernelCutoff (I := I) (M := M) α with hχ_def
  set w : M → ℝ := fun b : M =>
    Real.sqrt
      (∑ i : Fin (Module.finrank ℝ E),
        ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
            (TensorRSSpace.toModel
              (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                (tangentSpaceModelContinuousLinearEquiv (I := I) b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2) with hw_def
  have hfun_eq : cutoffCovNormSumFun (I := I) (M := M) g r s S α =
      fun b : M => ((χ : C^∞⟮I, M; ℝ⟯) : M → ℝ) b • w b := by
    funext b
    rw [cutoffCovNormSumFun]
    rfl
  rw [hfun_eq]
  refine continuous_of_tsupport (fun x hx => ?_)
  have hx_support : x ∈ tsupport ((χ : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    tsupport_smul_subset_left
      (f := fun b : M => ((χ : C^∞⟮I, M; ℝ⟯) : M → ℝ) b) (g := w) hx
  have hx_source : x ∈ (chartAt H α).source :=
    chartKernelCutoff_tsupport_subset_source (I := I) (M := M) α hx_support
  have hχ_contAt : ContinuousAt ((χ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
    (χ.contMDiff.continuous).continuousAt
  have hw_contOn : ContinuousOn w ((chartAt H α).source) := by
    rw [hw_def]
    exact (ChartPartial.covNormSqSum_continuousOn_chart_source (I := I) (M := M)
      g r s S α).sqrt
  have hw_contAt : ContinuousAt w x :=
    hw_contOn.continuousAt ((chartAt H α).open_source.mem_nhds hx_source)
  exact hχ_contAt.smul hw_contAt

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma cutoffCovNormSumFun_measurable
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) :
    Measurable (cutoffCovNormSumFun (I := I) (M := M) g r s S α) :=
  (cutoffCovNormSumFun_continuous (I := I) (M := M) g r s S α).measurable

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
lemma cutoffCovDerivComponent_le_chartPushedRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (y : EuclN) :
    ‖cutoffCovDerivComponent (I := I) (M := M) g r s S α k Idx Jdx y‖ ≤
      (Estimates.ChartComponent.chartComponentProjectionUniformBound (E := E) r s •
        Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
          (cutoffCovNormSumFun (I := I) (M := M) g r s S α)) y := by
  classical
  set C_proj : ℝ := Estimates.ChartComponent.chartComponentProjectionUniformBound (E := E) r s
    with hC_proj_def
  have hC_proj_nn : 0 ≤ C_proj :=
    Estimates.ChartComponent.chartComponentProjectionUniformBound_nonneg (E := E) r s
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
      with hb_def
    have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
      ChartPartial.chartBasePoint_mem_chartLeviCivitaGoodSet (I := I) (M := M) α hy
    have hb_source : b ∈ (chartAt H α).source := by
      have := Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
      rwa [← hb_def] at this
    have hχ_nn : 0 ≤ ((chartKernelCutoff (I := I) (M := M) α
        : C^∞⟮I, M; ℝ⟯) : M → ℝ) b :=
      (chartKernelCutoff_mem_Icc (I := I) (M := M) α b).1
    have hcut_eval : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (⇑(chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯)) y =
          ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b := by
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (⇑(chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯)) hy]
    have hcov_eval : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (cutoffCovNormSumFun (I := I) (M := M) g r s S α) y =
          cutoffCovNormSumFun (I := I) (M := M) g r s S α b := by
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (cutoffCovNormSumFun (I := I) (M := M) g r s S α) hy]
    have hcomp_eq :
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
              (chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b)) =
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx
            (ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
              (TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b))))) := by
      exact congrArg (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx)
        ((congrArg
          ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b)
          (tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
            g r s S α k hb_good).symm).trans
          (TrivProj.triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
            r s α hb_source
            (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)))))
    set X : TensorRSModel r s ℝ E :=
      ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)))) with hX_def
    have h_proj_le :
        ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx X‖ ≤
          C_proj * ‖X‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (Estimates.ChartComponent.tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx)
          (norm_nonneg _))
    have h_norm_le_sqrt :
        ‖X‖ ≤
          Real.sqrt
            (∑ i : Fin (Module.finrank ℝ E),
              ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                  (TensorRSSpace.toModel
                    (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                      (tangentSpaceModelContinuousLinearEquiv (I := I) b
                        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2) := by
      have hsq_le :
          ‖X‖ ^ 2 ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                  (TensorRSSpace.toModel
                    (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                      (tangentSpaceModelContinuousLinearEquiv (I := I) b
                        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun i : Fin (Module.finrank ℝ E) =>
            ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                (TensorRSSpace.toModel
                  (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                    (tangentSpaceModelContinuousLinearEquiv (I := I) b
                      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      have hX_eq : ‖X‖ = Real.sqrt (‖X‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      rw [hX_eq]
      exact Real.sqrt_le_sqrt hsq_le
    unfold cutoffCovDerivComponent
    rw [hcomp_eq, hcut_eval]
    have h_norm_prod :
        ‖((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx X‖ =
          ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
            ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx X‖ := by
      rw [norm_mul, Real.norm_of_nonneg hχ_nn]
    have hRHS_eq :
        (C_proj •
          Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
            (cutoffCovNormSumFun (I := I) (M := M) g r s S α)) y =
          C_proj *
            (((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯)
                : M → ℝ) b *
              Real.sqrt
                (∑ i : Fin (Module.finrank ℝ E),
                  ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
                      (TensorRSSpace.toModel
                        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                          (tangentSpaceModelContinuousLinearEquiv (I := I) b
                            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2)) := by
      change C_proj * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (cutoffCovNormSumFun (I := I) (M := M) g r s S α) y = _
      rw [hcov_eval]
      rfl
    rw [h_norm_prod, hRHS_eq]
    set w : ℝ :=
      Real.sqrt
        (∑ i : Fin (Module.finrank ℝ E),
          ‖ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s
              (TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))‖ ^ 2) with hw_def
    have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
    have h_proj_le_w :
        ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx X‖ ≤
          C_proj * w :=
      h_proj_le.trans
        (mul_le_mul_of_nonneg_left h_norm_le_sqrt hC_proj_nn)
    calc ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
            ‖DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx X‖
        ≤ ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
            (C_proj * w) :=
          mul_le_mul_of_nonneg_left h_proj_le_w hχ_nn
      _ = C_proj *
            (((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯)
                : M → ℝ) b * w) := by
          ring
  · have hcov_zero : Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
        (cutoffCovNormSumFun (I := I) (M := M) g r s S α) y = 0 :=
      Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α
        (cutoffCovNormSumFun (I := I) (M := M) g r s S α) hy
    have hcomp_zero : cutoffCovDerivComponent (I := I) (M := M)
        g r s S α k Idx Jdx y = 0 := by
      unfold cutoffCovDerivComponent
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α
        (⇑(chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯)) hy,
        zero_mul]
    rw [hcomp_zero, norm_zero]
    change (0 : ℝ) ≤ C_proj * Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α
      (cutoffCovNormSumFun (I := I) (M := M) g r s S α) y
    rw [hcov_zero, mul_zero]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.ChartPartialUniformBound

end
