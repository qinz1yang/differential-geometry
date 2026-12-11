module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ComponentFormula
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.FrameInvariance
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivativeAgreement
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm.Defs

public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise)
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covChartMetricGram_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y =
      Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (tensorChartBasisElement (E := E) r s P.1 P.2)
        (tensorChartBasisElement (E := E) r s Q.1 Q.2) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covChartMetricGram_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y =
      ChartForm.covChartMetricGram (I := I) (M := M) g r s α Q P y := by
  rw [covChartMetricGram_def, covChartMetricGram_def]
  exact Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_symm (I := I) (M := M) g r s α
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
    (tensorChartBasisElement (E := E) r s P.1 P.2)
    (tensorChartBasisElement (E := E) r s Q.1 Q.2)

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGram_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) :
    ContDiffOn ℝ ∞ (ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hbase : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (tensorChartBasisElement (E := E) r s Q.1 Q.2))
      (trivializationAt E (TangentSpace I) α).baseSet :=
    Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_contMDiffOn (I := I) (M := M) g r s α
      (tensorChartBasisElement (E := E) r s P.1 P.2)
      (tensorChartBasisElement (E := E) r s Q.1 Q.2)
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
      (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hcomp_E : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      ((fun b : M =>
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2)
            (tensorChartBasisElement (E := E) r s Q.1 Q.2)) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hbase.comp hsymm (fun _ hy =>
      DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_symm_mem_trivializationAt_baseSet
        (I := I) α hy)
  have hcontDiff_E : ContDiffOn ℝ ∞
      ((fun b : M =>
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2)
            (tensorChartBasisElement (E := E) r s Q.1 Q.2)) ∘
        (extChartAt I α).symm)
      (extChartAt I α).target :=
    hcomp_E.contDiffOn
  have hcomp_eucl : ContDiffOn ℝ ∞
      (((fun b : M =>
            Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2)) ∘
          (extChartAt I α).symm) ∘
        (toEuclidean.symm :
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E))
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hcontDiff_E.comp ?_ ?_
    · exact (toEuclidean (E := E)).symm.contDiff.contDiffOn
    · intro y hy
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
      exact hy
  exact hcomp_eucl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartTensorInnerPointwise_rs_model_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (X Y : TensorRSModel r s ℝ E) :
    Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b X Y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
            (tensorChartComponentProjection (E := E) r s P.1 P.2 X *
              tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y) := by
  classical
  have hX : X = ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      tensorChartComponentProjection (E := E) r s P.1 P.2 X •
        tensorChartBasisElement (E := E) r s P.1 P.2 := by
    rw [Fintype.sum_prod_type
      (f := fun P : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)) =>
        tensorChartComponentProjection (E := E) r s P.1 P.2 X •
          tensorChartBasisElement (E := E) r s P.1 P.2)]
    exact DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s X
  have hY : Y = ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
        tensorChartBasisElement (E := E) r s Q.1 Q.2 := by
    rw [Fintype.sum_prod_type
      (f := fun Q : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)) =>
        tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
          tensorChartBasisElement (E := E) r s Q.1 Q.2)]
    exact DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s Y
  conv_lhs => rw [hX]
  rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        (∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          tensorChartComponentProjection (E := E) r s P.1 P.2 X •
            tensorChartBasisElement (E := E) r s P.1 P.2) Y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        tensorChartComponentProjection (E := E) r s P.1 P.2 X *
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2) Y from ?_]
  · refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2) Y =
        Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) from by rw [← hY]]
    rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) =
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y *
            Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) from ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      ring
    · induction (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)))) using Finset.induction with
      | empty =>
          rw [Finset.sum_empty, Finset.sum_empty]
          rw [show (0 : TensorRSModel r s ℝ E) =
              (0 : ℝ) • tensorChartBasisElement (E := E) r s P.1 P.2 from
            (zero_smul ℝ _).symm]
          rw [Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_right, zero_mul]
      | insert Q A hQ ih =>
          rw [Finset.sum_insert hQ, Finset.sum_insert hQ]
          rw [Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_add_right,
            Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_right, ih]
  · induction (Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))) using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : TensorRSModel r s ℝ E) =
            (0 : ℝ) • (0 : TensorRSModel r s ℝ E) from
          (smul_zero (0 : ℝ)).symm]
        rw [Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_left, zero_mul]
    | insert P A hP ih =>
        rw [Finset.sum_insert hP, Finset.sum_insert hP]
        rw [Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_add_left,
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_smul_left, ih]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_toModel_eq_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (chartAt H α).source)
    (X Y : TensorRSSpace r s I b) :
    tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel X) (TensorRSSpace.toModel Y) =
      Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b X)
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b
          Y) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := hb
  rw [Spectral.Tensor.TrivProj.triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb X]
  rw [Spectral.Tensor.TrivProj.triv_continuousLinearMapAt_eq_chartRSTwistInv_toModel (I := I) (M := M)
    r s α hb Y]
  rw [Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise (I := I) (M := M)
    g r s α hb_base
    (Spectral.Tensor.ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s (TensorRSSpace.toModel X))
    (Spectral.Tensor.ChartTensor.InnerBounds.chartRSTwistInv (I := I) (M := M) α b r s (TensorRSSpace.toModel Y))]
  rw [Spectral.Tensor.ChartTensor.InnerBounds.chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb_base r s
    (TensorRSSpace.toModel X)]
  rw [Spectral.Tensor.ChartTensor.InnerBounds.chartRSTwist_chartRSTwistInv (I := I) (M := M) α hb_base r s
    (TensorRSSpace.toModel Y)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorInnerPointwise_toModel_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (chartAt H α).source)
    (X Y : TensorRSSpace r s I b) :
    tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel X) (TensorRSSpace.toModel Y) =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
            (wrappedComponentProj (I := I) (M := M) r s α b P.1 P.2 X *
              wrappedComponentProj (I := I) (M := M) r s α b Q.1 Q.2 Y) := by
  classical
  rw [tensorInnerPointwise_toModel_eq_chart (I := I) (M := M) g r s α hb X Y]
  rw [chartTensorInnerPointwise_rs_model_eq_component_sum (I := I) (M := M)
    g r s α b
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b X)
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ b Y)]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [wrappedComponentProj_apply, wrappedComponentProj_apply]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartTensorRSCovariantDerivative_locality
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X Y : Π b' : M, TangentSpace I b') (b : M)
    (hXY : X b = Y b) :
    chartTensorRSCovariantDerivative (I := I) r s g α T X b =
      chartTensorRSCovariantDerivative (I := I) r s g α T Y b := by
  classical
  have hparallel : chartLeviCivitaParallelCLM (I := I) g α b X =
      chartLeviCivitaParallelCLM (I := I) g α b Y := by
    unfold chartLeviCivitaParallelCLM
    rw [hXY]
  rw [chartTensorRSCovariantDerivative_def, chartTensorRSCovariantDerivative_def,
    hXY]
  have hinput : (∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α T X b k) =
      ∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α T Y b k := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold chartTensorRSInputSlotCorrection
    rw [hparallel]
  have houtput : (∑ l : Fin s,
        chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l) =
      ∑ l : Fin s,
        chartTensorRSOutputSlotCorrection (I := I) r s g α T Y b l := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold chartTensorRSOutputSlotCorrection
    rw [hparallel]
  rw [hinput, houtput]

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
lemma tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)) =
      chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m) b := by
  classical
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  obtain ⟨Xfield, hXfield⟩ :=
    ContMDiffSection.exists_eq_at (I := I) (F := E)
      (V := (TangentSpace I : M → Type _)) (n := (⊤ : ℕ∞)) b
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)
  have hXfield' : Xfield.toFun b = DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b := hXfield
  have hagree := chartTensorRSCovariantDerivative_eq_abstract_on_chartLeviCivitaGoodSet (I := I)
    (M := M)
    g r s α S.toSection Xfield hb
  have hloc := chartTensorRSCovariantDerivative_locality (I := I) r s g α
    S.toSection Xfield.toFun (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m) b hXfield'
  calc CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b))
      = TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
          (leviCivitaConnection (I := I) g) (fun y : M => S.toSection y) b
          (Xfield.toFun b) := by
        rw [CovariantGradient.tensorCovDerivAt_def,
          (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply,
          hXfield']
    _ = chartTensorRSCovariantDerivative (I := I) r s g α
          (fun y : M => S.toSection y) Xfield.toFun b := hagree.symm
    _ = chartTensorRSCovariantDerivative (I := I) r s g α
          (fun y : M => S.toSection y) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m) b :=
        hloc

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalIntegrand_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S T α y =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α Q.1 Q.2)) y := rfl

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalIntegrand_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s S T α y =
      ChartForm.covPrincipalIntegrand (I := I) (M := M) g r s T S α y := by
  classical
  rw [covPrincipalIntegrand_def, covPrincipalIntegrand_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [covChartMetricGram_symm (I := I) (M := M) g r s α Q P y]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α l k y =
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y from ?_]
  · ring
  · rw [DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_def, DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_def, chartInvGramOnE_def,
      chartInvGramOnE_def]
    have hHerm : (chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).IsHermitian := by
      unfold chartInvGramMatrix
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_isHermitian (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y))).inv
    have hsymm := hHerm.apply k l
    rw [star_trivial] at hsymm
    exact hsymm

omit [CompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem tensorCovDerivPointwiseInner_chart_eq_component_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Spectral.Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y) *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hb_chart : b ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]
    exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [extChartAt_source]; exact hb_chart
    · rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
    · exact hb_int
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
  rw [← Spectral.Tensor.Variational.chartTensorCovDerivPointwiseInner_eq_tensorCovDerivPointwiseInner
    (I := I) (M := M) g α r s S T hb_base]
  unfold Spectral.Tensor.Variational.chartTensorCovDerivPointwiseInner
  have hcov_S : ∀ i : Fin (Module.finrank ℝ E),
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)) =
        chartTensorRSCovariantDerivative (I := I) r s g α S.toSection
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i) b := fun i =>
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
      g r s S α i hb_good
  have hcov_T : ∀ j : Fin (Module.finrank ℝ E),
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
          (tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)) =
        chartTensorRSCovariantDerivative (I := I) r s g α T.toSection
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j) b := fun j =>
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
      g r s T α j hb_good
  have hG_entry : ∀ i j : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j =
        DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y := by
    intro i j
    rw [DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_def, chartInvGramOnE_def]
    show (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j =
      chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm (toEuclidean.symm y)) i j
    rw [chartInvGramMatrix]
  have hsum_rewrite :
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j *
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
              (TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))))) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y *
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (chartTensorRSCovariantDerivative (I := I) r s g α
                  S.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i) b))
              (TensorRSSpace.toModel
                (chartTensorRSCovariantDerivative (I := I) r s g α
                  T.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j) b)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hcov_S i, hcov_T j, hG_entry i j]
  rw [hsum_rewrite]
  have hinner_expand : ∀ i j : Fin (Module.finrank ℝ E),
      tensorInnerPointwise (I := I) (M := M) g r s b
          (TensorRSSpace.toModel
            (chartTensorRSCovariantDerivative (I := I) r s g α
              S.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i) b))
          (TensorRSSpace.toModel
            (chartTensorRSCovariantDerivative (I := I) r s g α
              T.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j) b)) =
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                (tensorChartBasisElement (E := E) r s P.1 P.2)
                (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
              ((DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) i
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s S α P.1 P.2)) y +
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s S α i P.1 P.2 y) *
                (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j
                    (Integration.Measure.Chart.chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α Q.1 Q.2)) y +
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α j Q.1 Q.2 y)) := by
    intro i j
    rw [tensorInnerPointwise_toModel_eq_component_sum (I := I) (M := M)
      g r s α hb_chart
      (chartTensorRSCovariantDerivative (I := I) r s g α
        S.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i) b)
      (chartTensorRSCovariantDerivative (I := I) r s g α
        T.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j) b)]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    have hSproj : wrappedComponentProj (I := I) (M := M) r s α b P.1 P.2
          (chartTensorRSCovariantDerivative (I := I) r s g α
            S.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i) b) =
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) i
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α P.1 P.2)) y +
          covDerivLowerOrderTerm (I := I) (M := M) g r s S α i P.1 P.2 y := by
      rw [wrappedComponentProj_apply]
      exact covDerivComponent_eq_euclidPartial_add_lowerOrder (I := I) (M := M)
        g r s S α i P.1 P.2 hy
    have hTproj : wrappedComponentProj (I := I) (M := M) r s α b Q.1 Q.2
          (chartTensorRSCovariantDerivative (I := I) r s g α
            T.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j) b) =
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j
            (Integration.Measure.Chart.chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s T α Q.1 Q.2)) y +
          covDerivLowerOrderTerm (I := I) (M := M) g r s T α j Q.1 Q.2 y := by
      rw [wrappedComponentProj_apply]
      exact covDerivComponent_eq_euclidPartial_add_lowerOrder (I := I) (M := M)
        g r s T α j Q.1 Q.2 hy
    rw [hSproj, hTproj]
  have hLHS : (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y *
          tensorInnerPointwise (I := I) (M := M) g r s b
            (TensorRSSpace.toModel
              (chartTensorRSCovariantDerivative (I := I) r s g α
                S.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i) b))
            (TensorRSSpace.toModel
              (chartTensorRSCovariantDerivative (I := I) r s g α
                T.toSection (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j) b))) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y *
              Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                  (tensorChartBasisElement (E := E) r s P.1 P.2)
                  (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                ((DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) i
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α i P.1 P.2 y) *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α j Q.1 Q.2 y)) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hinner_expand i j, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    ring
  rw [hLHS]
  have hRHS : (∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α k P.1 P.2 y) *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α l Q.1 Q.2 y)) =
      ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y *
              Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                  (tensorChartBasisElement (E := E) r s P.1 P.2)
                  (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                ((DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) i
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s S α P.1 P.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s S α i P.1 P.2 y) *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j
                      (Integration.Measure.Chart.chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α Q.1 Q.2)) y +
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α j Q.1 Q.2 y)) := by
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [covChartMetricGram_def, ← hb_def, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hRHS]
  set termFun :
      (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) →
        ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))) ×
        ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))) → ℝ :=
    fun ij PQ =>
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α ij.1 ij.2 y *
        Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s PQ.1.1 PQ.1.2)
            (tensorChartBasisElement (E := E) r s PQ.2.1 PQ.2.2) *
          ((DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) ij.1
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α PQ.1.1 PQ.1.2)) y +
              covDerivLowerOrderTerm (I := I) (M := M)
                g r s S α ij.1 PQ.1.1 PQ.1.2 y) *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) ij.2
                (Integration.Measure.Chart.chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s T α PQ.2.1 PQ.2.2)) y +
              covDerivLowerOrderTerm (I := I) (M := M)
                g r s T α ij.2 PQ.2.1 PQ.2.2 y)) with htermFun_def
  have hLHS_prod :
      (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          ∑ PQ : ((Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E))) ×
                  ((Fin r → Fin (Module.finrank ℝ E)) ×
                    (Fin s → Fin (Module.finrank ℝ E))),
            termFun ij PQ) =
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y *
                Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                    (tensorChartBasisElement (E := E) r s P.1 P.2)
                    (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                  ((DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) i
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α i P.1 P.2 y) *
                    (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α j Q.1 Q.2 y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Fintype.sum_prod_type]
  have hRHS_prod :
      (∑ PQ : ((Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E))) ×
                ((Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E))),
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            termFun ij PQ) =
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
            ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α i j y *
                Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
                    (tensorChartBasisElement (E := E) r s P.1 P.2)
                    (tensorChartBasisElement (E := E) r s Q.1 Q.2) *
                  ((DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) i
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s S α P.1 P.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s S α i P.1 P.2 y) *
                    (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α Q.1 Q.2)) y +
                      covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α j Q.1 Q.2 y)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [Fintype.sum_prod_type]
  rw [← hLHS_prod, ← hRHS_prod, Finset.sum_comm]




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv
