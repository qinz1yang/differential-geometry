module

public import DifferentialGeometry.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientLpNormPerIndex
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.Basic

public section

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.HebeyBlock.TensorChartComponentSobolev




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Spectral.Tensor.Variational
open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [local instance] borel

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartTensorRSCovariantDerivative_pou_mul_sqrt_sum_norm_sq_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensorH1 g r s) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    AEStronglyMeasurable
      (fun b : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
          Real.sqrt
            (∑ k : Fin (Module.finrank ℝ E),
              ‖chartTensorRSCovariantDerivative (I := I) r s g α
                  (fun b' => S.toCcTensor.toSection b')
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b‖ ^ 2))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  borelize E M
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  set ρ : M → ℝ := fun x : M =>
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x with hρ_def
  set f : M → ℝ := fun b : M =>
    ρ b *
      Real.sqrt
        (∑ k : Fin (Module.finrank ℝ E),
          ‖chartTensorRSCovariantDerivative (I := I) r s g α
              (fun b' => S.toCcTensor.toSection b')
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b‖ ^ 2) with hf_def
  have h_indicator_eq :
      f = (tsupport ρ).indicator f := by
    funext b
    by_cases hb : b ∈ tsupport ρ
    · rw [Set.indicator_of_mem hb]
    · rw [Set.indicator_of_notMem hb]
      have hρ_zero : ρ b = 0 := by
        by_contra hne
        exact hb (subset_tsupport _ hne)
      rw [hf_def]; simp only [hρ_zero, zero_mul]
  have h_meas : MeasurableSet (tsupport ρ) :=
    (isClosed_tsupport _).measurableSet
  rw [h_indicator_eq, aestronglyMeasurable_indicator_iff h_meas]
  refine ContinuousOn.aestronglyMeasurable_of_isCompact ?_
    ((isClosed_tsupport _).isCompact)
    h_meas
  have hsub : tsupport ρ ⊆ (chartAt H α).source :=
    Elliptic.pouTsupport_subset_chartAt_source (I := I) (M := M) α
  have h_pou_on : ContinuousOn ρ (tsupport ρ) := by
    rw [hρ_def]
    exact ((chartAtlasPOU I M α).contMDiff.continuous).continuousOn
  have h_sumsq : ContinuousOn
      (fun b : M =>
        ∑ k : Fin (Module.finrank ℝ E),
          ‖chartTensorRSCovariantDerivative (I := I) r s g α
              (fun b' => S.toCcTensor.toSection b')
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b‖ ^ 2)
      (chartAt H α).source := by
    refine continuousOn_finsetSum _ (fun k _ => ?_)
    have h_deriv :
        ContinuousOn
          (fun b : M =>
            (TotalSpace.mk' (TensorRSModel r s ℝ E)
              (E := fun y : M => TensorRSSpace r s I y) b
              (chartTensorRSCovariantDerivative (I := I) r s g α
                (fun b' => S.toCcTensor.toSection b')
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b) :
              TotalSpace (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y)))
          (chartAt H α).source := by
      have hbase_eq :
          (trivializationAt E (TangentSpace I) α).baseSet =
            (chartAt H α).source :=
        DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source α
      have hsmooth :=
        tensorCovDeriv_chartBasis_contMDiffOn (I := I) (M := M) g r s
          S.toCcTensor α k
      have hcont :
          ContinuousOn
            (fun b : M =>
              (TotalSpace.mk' (TensorRSModel r s ℝ E)
                (E := fun y : M => TensorRSSpace r s I y) b
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S.toCcTensor b
                  (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)) :
                TotalSpace (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y)))
            (trivializationAt E (TangentSpace I) α).baseSet :=
        hsmooth.continuousOn
      rw [hbase_eq] at hcont
      refine hcont.congr ?_
      intro b hb
      have hcov_eq :=
        Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.chartTensorRSCovariantDerivative_eq_tensorCovDerivAt_at
          (I := I) (M := M) g r s α S.toCcTensor (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) hb
      simp only [hcov_eq]
    have h_inner : ContinuousOn
        (fun b : M =>
          (⟪chartTensorRSCovariantDerivative (I := I) r s g α
                (fun b' => S.toCcTensor.toSection b')
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b,
            chartTensorRSCovariantDerivative (I := I) r s g α
                (fun b' => S.toCcTensor.toSection b')
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b⟫_ℝ : ℝ))
        (chartAt H α).source :=
      ContinuousOn.inner_bundle
        h_deriv
        h_deriv
    refine h_inner.congr ?_
    intro b _
    exact (real_inner_self_eq_norm_sq _).symm
  have h_sqrt : ContinuousOn
      (fun b : M =>
        Real.sqrt
          (∑ k : Fin (Module.finrank ℝ E),
            ‖chartTensorRSCovariantDerivative (I := I) r s g α
                (fun b' => S.toCcTensor.toSection b')
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k) b‖ ^ 2))
      (chartAt H α).source :=
    Real.continuous_sqrt.comp_continuousOn h_sumsq
  exact h_pou_on.mul (h_sqrt.mono hsub)




end DifferentialGeometry.Analysis.Sobolev.HebeyBlock.TensorChartComponentSobolev

end
