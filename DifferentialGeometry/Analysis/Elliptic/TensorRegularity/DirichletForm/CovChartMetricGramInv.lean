module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm
public import DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.CovChartMetricGramInv.Defs

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm




open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covChartMetricGramMatrix_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (P Q : CovChartMetricGramInv.CompIdx E r s) :
    CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q =
      CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covChartMetricGramMatrix_isSymm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsSymm := by
  refine Matrix.IsSymm.ext (fun P Q => ?_)
  rw [covChartMetricGramMatrix_apply, covChartMetricGramMatrix_apply]
  exact CovDeriv.covChartMetricGram_symm (I := I) (M := M) g r s α Q P y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartInner_eq_gramMatrix_quadratic
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (X Y : TensorRSModel r s ℝ E) :
    Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) X Y =
      ∑ P : CovChartMetricGramInv.CompIdx E r s, ∑ Q : CovChartMetricGramInv.CompIdx E r s,
        CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
          (tensorChartComponentProjection (E := E) r s P.1 P.2 X *
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y) := by
  classical
  have hX : X = ∑ P : CovChartMetricGramInv.CompIdx E r s,
      tensorChartComponentProjection (E := E) r s P.1 P.2 X •
        tensorChartBasisElement (E := E) r s P.1 P.2 := by
    rw [Fintype.sum_prod_type
      (f := fun P : CovChartMetricGramInv.CompIdx E r s =>
        tensorChartComponentProjection (E := E) r s P.1 P.2 X •
          tensorChartBasisElement (E := E) r s P.1 P.2)]
    exact DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s X
  have hY : Y = ∑ Q : CovChartMetricGramInv.CompIdx E r s,
      tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
        tensorChartBasisElement (E := E) r s Q.1 Q.2 := by
    rw [Fintype.sum_prod_type
      (f := fun Q : CovChartMetricGramInv.CompIdx E r s =>
        tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
          tensorChartBasisElement (E := E) r s Q.1 Q.2)]
    exact DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s Y
  conv_lhs => rw [hX]
  rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (∑ P : CovChartMetricGramInv.CompIdx E r s,
          tensorChartComponentProjection (E := E) r s P.1 P.2 X •
            tensorChartBasisElement (E := E) r s P.1 P.2) Y =
      ∑ P : CovChartMetricGramInv.CompIdx E r s,
        tensorChartComponentProjection (E := E) r s P.1 P.2 X *
          Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            (tensorChartBasisElement (E := E) r s P.1 P.2) Y from ?_]
  · refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorChartBasisElement (E := E) r s P.1 P.2) Y =
        Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : CovChartMetricGramInv.CompIdx E r s,
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) from by rw [← hY]]
    rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (∑ Q : CovChartMetricGramInv.CompIdx E r s,
            tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y •
              tensorChartBasisElement (E := E) r s Q.1 Q.2) =
        ∑ Q : CovChartMetricGramInv.CompIdx E r s,
          tensorChartComponentProjection (E := E) r s Q.1 Q.2 Y *
            Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              (tensorChartBasisElement (E := E) r s P.1 P.2)
              (tensorChartBasisElement (E := E) r s Q.1 Q.2) from ?_]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [covChartMetricGramMatrix_apply, CovDeriv.covChartMetricGram_def]
      ring
    · induction (Finset.univ : Finset (CovChartMetricGramInv.CompIdx E r s)) using Finset.induction with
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
  · induction (Finset.univ : Finset (CovChartMetricGramInv.CompIdx E r s)) using Finset.induction with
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

private noncomputable def gramCoeffTensor (r s : ℕ) (v : CovChartMetricGramInv.CompIdx E r s → ℝ) :
    TensorRSModel r s ℝ E :=
  ∑ P : CovChartMetricGramInv.CompIdx E r s, v P • tensorChartBasisElement (E := E) r s P.1 P.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma tensorChartComponentProjection_gramCoeffTensor (r s : ℕ)
    (v : CovChartMetricGramInv.CompIdx E r s → ℝ) (P₀ : CovChartMetricGramInv.CompIdx E r s) :
    tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
        (gramCoeffTensor (E := E) r s v) = v P₀ := by
  classical
  rw [gramCoeffTensor, map_sum]
  rw [Finset.sum_eq_single P₀]
  · rw [map_smul, smul_eq_mul,
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_basisElement (E := E) r s P₀.1 P₀.1 P₀.2 P₀.2]
    simp
  · intro P _ hP
    rw [map_smul, smul_eq_mul,
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_basisElement (E := E) r s P₀.1 P.1 P₀.2 P.2]
    by_cases h1 : P₀.1 = P.1
    · by_cases h2 : P.2 = P₀.2
      · have hPP₀ : P = P₀ := Prod.ext h1.symm h2
        exact absurd hPP₀ hP
      · rw [ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul, mul_zero]
  · intro hP₀
    exact absurd (Finset.mem_univ P₀) hP₀

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma gramCoeffTensor_ne_zero (r s : ℕ) {v : CovChartMetricGramInv.CompIdx E r s → ℝ}
    (hv : v ≠ 0) :
    gramCoeffTensor (E := E) r s v ≠ 0 := by
  intro hzero
  apply hv
  funext P₀
  have hproj := tensorChartComponentProjection_gramCoeffTensor (E := E) r s v P₀
  rw [hzero, map_zero] at hproj
  exact hproj.symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma gramMatrix_star_dotProduct_mulVec
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (v : CovChartMetricGramInv.CompIdx E r s → ℝ) :
    star v ⬝ᵥ (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y *ᵥ v) =
      ∑ P : CovChartMetricGramInv.CompIdx E r s, ∑ Q : CovChartMetricGramInv.CompIdx E r s,
        v P * CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
          v Q := by
  classical
  change (∑ P : CovChartMetricGramInv.CompIdx E r s,
      star v P * (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y *ᵥ v) P) =
    ∑ P : CovChartMetricGramInv.CompIdx E r s, ∑ Q : CovChartMetricGramInv.CompIdx E r s,
      v P * CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q * v Q
  refine Finset.sum_congr rfl (fun P _ => ?_)
  change star (v P) *
      (∑ Q : CovChartMetricGramInv.CompIdx E r s,
        CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q * v Q) =
    ∑ Q : CovChartMetricGramInv.CompIdx E r s,
      v P * CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q * v Q
  rw [Finset.mul_sum, star_trivial]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  ring

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGramMatrix_posDef
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y).PosDef := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
  have hSymm : (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsSymm :=
    covChartMetricGramMatrix_isSymm (I := I) (M := M) g r s α y
  have hHerm :
      (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsHermitian := by
    refine Matrix.IsHermitian.ext (fun P Q => ?_)
    rw [star_trivial]
    exact hSymm.apply P Q
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm (fun v hv => ?_)
  rw [gramMatrix_star_dotProduct_mulVec (I := I) (M := M) g r s α y v]
  have hquad := chartInner_eq_gramMatrix_quadratic (I := I) (M := M) g r s α
    (y := y) (gramCoeffTensor (E := E) r s v) (gramCoeffTensor (E := E) r s v)
  have hsum_eq :
      (∑ P : CovChartMetricGramInv.CompIdx E r s, ∑ Q : CovChartMetricGramInv.CompIdx E r s,
          CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
            (tensorChartComponentProjection (E := E) r s P.1 P.2
                (gramCoeffTensor (E := E) r s v) *
              tensorChartComponentProjection (E := E) r s Q.1 Q.2
                (gramCoeffTensor (E := E) r s v))) =
        ∑ P : CovChartMetricGramInv.CompIdx E r s, ∑ Q : CovChartMetricGramInv.CompIdx E r s,
          v P * CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q *
            v Q := by
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [tensorChartComponentProjection_gramCoeffTensor (E := E) r s v P,
      tensorChartComponentProjection_gramCoeffTensor (E := E) r s v Q]
    ring
  rw [hsum_eq] at hquad
  rw [← hquad, ← hb_def]
  exact Spectral.Tensor.ChartTensor.InnerBounds.chartTensorInnerPointwise_rs_model_pos_of_ne_zero (I := I) (M := M)
    g r s α hb_base (gramCoeffTensor_ne_zero (E := E) r s hv)

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covChartMetricGramMatrix_det_pos
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    0 < (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y).det :=
  (covChartMetricGramMatrix_posDef (I := I) (M := M) g r s α hy).det_pos

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGramInv_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y *
        CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y = 1 := by
  rw [CovChartMetricGramInv.covChartMetricGramInv]
  exact Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr
      (ne_of_gt (covChartMetricGramMatrix_det_pos (I := I) (M := M) g r s α hy)))

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem mul_covChartMetricGramInv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y *
        CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y = 1 := by
  rw [CovChartMetricGramInv.covChartMetricGramInv]
  exact Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr
      (ne_of_gt (covChartMetricGramMatrix_det_pos (I := I) (M := M) g r s α hy)))

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covChartMetricGramMatrix_entry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y P Q)
      (chartTargetEuclid (I := I) (M := M) α) :=
  CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covChartMetricGramInv_entry_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P Q : CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y P Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h := contDiffOn_inv_of_entries
    (U := chartTargetEuclid (I := I) (M := M) α)
    (N := fun y => CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y)
    (fun P Q => covChartMetricGramMatrix_entry_contDiffOn (I := I) (M := M)
      g r s α P Q)
    (fun y hy => ne_of_gt (covChartMetricGramMatrix_det_pos (I := I) (M := M)
      g r s α hy)) P Q
  simpa only [CovChartMetricGramInv.covChartMetricGramInv] using h

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem covChartMetricGramInv_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (P Q : CovChartMetricGramInv.CompIdx E r s) :
    CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y P Q =
      CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P := by
  classical
  have hSymm : (CovChartMetricGramInv.covChartMetricGramMatrix (I := I) (M := M) g r s α y).IsSymm :=
    covChartMetricGramMatrix_isSymm (I := I) (M := M) g r s α y
  have hInvSymm : (CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y).IsSymm := by
    unfold Matrix.IsSymm
    rw [CovChartMetricGramInv.covChartMetricGramInv, Matrix.transpose_nonsing_inv, hSymm.eq]
  exact hInvSymm.apply Q P




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm
