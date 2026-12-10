module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousOn
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.CovDerivPointwise

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (gramMatrixAt
    gramMatrixAt_apply
    gramMatrixAt_inv_isHermitian
    gramMatrixAt_inv_posSemidef
    gramMatrixAt_isHermitian
    modelInnerAt
    modelInnerAt_apply
    modelInnerAt_pos_of_ne_zero
    modelInnerAt_symm
    tensorInnerPointwise
    tensorInnerPointwise_add_left
    tensorInnerPointwise_add_right
    tensorInnerPointwise_smul_left
    tensorInnerPointwise_smul_right
    tensorInnerPointwise_zero_left
    tensorInnerPointwise_zero_right)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Variational




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def chartTensorCovDerivPointwiseInner
    (g : SmoothRiemannianMetric I M) (α : M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (b : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j *
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))))

private noncomputable def chartBasisTransitionMatrix (α : M) (b : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun k i =>
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))) k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisVecFiber_toModel_eq_sum_chartModelBasis
    (α : M) (b : M) (i : Fin (Module.finrank ℝ E)) :
    tangentSpaceModelContinuousLinearEquiv (I := I) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartBasisTransitionMatrix (I := I) α b k i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
  classical
  unfold chartBasisTransitionMatrix
  simp only [Matrix.of_apply]
  exact (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr
    (tangentSpaceModelContinuousLinearEquiv (I := I) b
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)))).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisTransitionMatrix_eq_toMatrix
    (α : M) (b : M) :
    chartBasisTransitionMatrix (I := I) α b =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).toMatrix
        (fun i : Fin (Module.finrank ℝ E) =>
          tangentSpaceModelContinuousLinearEquiv (I := I) b
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)) := by
  classical
  unfold chartBasisTransitionMatrix
  ext k i
  rw [Module.Basis.toMatrix_apply, Matrix.of_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisTransitionMatrix_isUnit
    (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    IsUnit (chartBasisTransitionMatrix (I := I) α b) := by
  classical
  rw [chartBasisTransitionMatrix_eq_toMatrix]
  set chartBasis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hb).map
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).toLinearEquiv with hCB_def
  have hfam_eq : (fun i : Fin (Module.finrank ℝ E) =>
      tangentSpaceModelContinuousLinearEquiv (I := I) b
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))
      = (chartBasis : Fin (Module.finrank ℝ E) → E) := by
    funext i
    rw [hCB_def]
    rw [Module.Basis.map_apply, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply]
    rfl
  rw [hfam_eq]
  refine ⟨⟨_, chartBasis.toMatrix (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E), ?_, ?_⟩, rfl⟩
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma modelInnerAt_bilinear_expand
    (g : SmoothRiemannianMetric I M) (b : M) {n : ℕ}
    (a c : Fin n → ℝ) (u : Fin n → E) :
    modelInnerAt (I := I) (M := M) g b
        (∑ k : Fin n, a k • u k) (∑ l : Fin n, c l • u l) =
      ∑ k : Fin n, ∑ l : Fin n,
        a k * c l * modelInnerAt (I := I) (M := M) g b (u k) (u l) := by
  classical
  have houter : modelInnerAt (I := I) (M := M) g b
        (∑ k : Fin n, a k • u k) =
      ∑ k : Fin n, a k • (modelInnerAt (I := I) (M := M) g b (u k)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul]
  rw [houter, sum_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [smul_apply, smul_eq_mul]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [map_smul, smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartGramMatrix_eq_transition
    (g : SmoothRiemannianMetric I M) (α : M) (b : M) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b =
      (chartBasisTransitionMatrix (I := I) α b)ᵀ *
        gramMatrixAt (I := I) (M := M) g b *
        chartBasisTransitionMatrix (I := I) α b := by
  classical
  set n := Module.finrank ℝ E with hn_def
  set T : Matrix (Fin n) (Fin n) ℝ :=
    chartBasisTransitionMatrix (I := I) α b with hT_def
  ext i j
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  rw [← (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b),
    ← (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm_apply_apply
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b), ← modelInnerAt_apply]
  rw [chartBasisVecFiber_toModel_eq_sum_chartModelBasis (I := I) α b i,
      chartBasisVecFiber_toModel_eq_sum_chartModelBasis (I := I) α b j]
  rw [modelInnerAt_bilinear_expand g b
        (fun k => T k i) (fun l => T l j) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)]
  rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.transpose_apply, gramMatrixAt_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorInnerPointwise_sum_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (b : M)
    {ι : Type*} (s' : Finset ι) (A : ι → TensorRSModel r s ℝ E)
    (c : ι → ℝ) (B : TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s b (∑ k ∈ s', c k • A k) B =
      ∑ k ∈ s', c k *
        tensorInnerPointwise (I := I) (M := M) g r s b (A k) B := by
  classical
  induction s' using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, tensorInnerPointwise_zero_left]
  | insert i₀ s'' hi₀ ih =>
      rw [Finset.sum_insert hi₀, tensorInnerPointwise_add_left,
          tensorInnerPointwise_smul_left, ih, Finset.sum_insert hi₀]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorInnerPointwise_sum_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (b : M)
    {ι : Type*} (s' : Finset ι) (A : TensorRSModel r s ℝ E)
    (B : ι → TensorRSModel r s ℝ E) (c : ι → ℝ) :
    tensorInnerPointwise (I := I) (M := M) g r s b A (∑ l ∈ s', c l • B l) =
      ∑ l ∈ s', c l *
        tensorInnerPointwise (I := I) (M := M) g r s b A (B l) := by
  classical
  induction s' using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, tensorInnerPointwise_zero_right]
  | insert j₀ s'' hj₀ ih =>
      rw [Finset.sum_insert hj₀, tensorInnerPointwise_add_right,
          tensorInnerPointwise_smul_right, ih, Finset.sum_insert hj₀]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma chartTensorCovDeriv_innerMatrix_eq_transition
    (g : SmoothRiemannianMetric I M) (α : M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (b : M)
    (i j : Fin (Module.finrank ℝ E)) :
    tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
            (tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)))) =
      ((chartBasisTransitionMatrix (I := I) α b)ᵀ *
          (Matrix.of fun k l : Fin (Module.finrank ℝ E) =>
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)))) *
          chartBasisTransitionMatrix (I := I) α b) i j := by
  classical
  set Tmat : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    chartBasisTransitionMatrix (I := I) α b with hTmat_def
  have hexp_i := chartBasisVecFiber_toModel_eq_sum_chartModelBasis (I := I) α b i
  have hexp_j := chartBasisVecFiber_toModel_eq_sum_chartModelBasis (I := I) α b j
  have hSi : DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b)) =
      ∑ k : Fin (Module.finrank ℝ E), Tmat k i •
        DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
    rw [hexp_i]
    unfold DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul, map_smul]
  have hTj : DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
        (tangentSpaceModelContinuousLinearEquiv (I := I) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)) =
      ∑ l : Fin (Module.finrank ℝ E), Tmat l j •
        DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l) := by
    rw [hexp_j]
    unfold DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [map_smul, map_smul]
  rw [hSi, hTj]
  have htoM_sum : ∀ (s' : Finset (Fin (Module.finrank ℝ E)))
      (f : Fin (Module.finrank ℝ E) → TensorRSSpace r s I b)
      (c : Fin (Module.finrank ℝ E) → ℝ),
      TensorRSSpace.toModel (∑ k ∈ s', c k • f k) =
        ∑ k ∈ s', c k • TensorRSSpace.toModel (f k) := by
    intro s' f c
    classical
    induction s' using Finset.induction with
    | empty => simp [TensorRSSpace.toModel_zero]
    | insert i₀ s'' hi₀ ih =>
        rw [Finset.sum_insert hi₀, TensorRSSpace.toModel_add,
            TensorRSSpace.toModel_smul, ih, Finset.sum_insert hi₀]
  have htoM_left := htoM_sum Finset.univ
    (fun k => DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))
    (fun k => Tmat k i)
  have htoM_right := htoM_sum Finset.univ
    (fun l => DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))
    (fun l => Tmat l j)
  rw [htoM_left, htoM_right]
  rw [tensorInnerPointwise_sum_left (I := I) (M := M) g r s b Finset.univ]
  conv_lhs =>
    rhs
    ext k
    rw [tensorInnerPointwise_sum_right (I := I) (M := M) g r s b Finset.univ]
    rw [Finset.mul_sum]
  rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Matrix.transpose_apply, Matrix.of_apply]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma chartTensorCovDerivPointwiseInner_eq_tensorCovDerivPointwiseInner
    (g : SmoothRiemannianMetric I M) (α : M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartTensorCovDerivPointwiseInner (I := I) (M := M) g α r s S T b =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T b := by
  classical
  set n := Module.finrank ℝ E
  set Tmat : Matrix (Fin n) (Fin n) ℝ :=
    chartBasisTransitionMatrix (I := I) α b with hTmat_def
  set Gmat : Matrix (Fin n) (Fin n) ℝ :=
    gramMatrixAt (I := I) (M := M) g b with hGmat_def
  set Bmat : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun k l : Fin n =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)))
    with hBmat_def
  unfold chartTensorCovDerivPointwiseInner
  unfold tensorCovDerivPointwiseInner
  have hG_eq : DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b = Tmatᵀ * Gmat * Tmat :=
    chartGramMatrix_eq_transition (I := I) g α b
  have hLHS_term_eq : ∀ i j : Fin n,
      tensorInnerPointwise (I := I) (M := M) g r s b
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
              (tangentSpaceModelContinuousLinearEquiv (I := I) b
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)))) =
        (Tmatᵀ * Bmat * Tmat) i j := by
    intro i j
    exact chartTensorCovDeriv_innerMatrix_eq_transition (I := I) (M := M) g α r s S T b i j
  have hLHS_rewrite :
      ∑ i : Fin n, ∑ j : Fin n,
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j *
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b))))
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
                  (tangentSpaceModelContinuousLinearEquiv (I := I) b
                    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b)))) =
        ∑ i : Fin n, ∑ j : Fin n,
          (Tmatᵀ * Gmat * Tmat)⁻¹ i j * (Tmatᵀ * Bmat * Tmat) i j := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hLHS_term_eq i j, hG_eq]
  rw [hLHS_rewrite]
  have hT_unit : IsUnit Tmat := chartBasisTransitionMatrix_isUnit (I := I) α hb
  exact Matrix.sum_inv_mul_eq_sum_inv_mul_of_congruent Tmat Gmat Bmat hT_unit

private noncomputable def frameTransitionMatrix
    (frame : Fin (Module.finrank ℝ E) → E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun k i => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (frame i)) k

omit [NeZero (Module.finrank ℝ E)] in
private lemma frame_eq_sum_chartModelBasis
    (frame : Fin (Module.finrank ℝ E) → E) (i : Fin (Module.finrank ℝ E)) :
    frame i =
      ∑ k : Fin (Module.finrank ℝ E),
        frameTransitionMatrix (E := E) frame k i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
  classical
  unfold frameTransitionMatrix
  simp only [Matrix.of_apply]
  exact ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr (frame i)).symm

omit [NeZero (Module.finrank ℝ E)] in
private lemma frameTransitionMatrix_isUnit
    (frame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    IsUnit (frameTransitionMatrix (E := E)
      (frame : Fin (Module.finrank ℝ E) → E)) := by
  classical
  have hmat : frameTransitionMatrix (E := E)
      (frame : Fin (Module.finrank ℝ E) → E) =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).toMatrix (frame : Fin (Module.finrank ℝ E) → E) := by
    unfold frameTransitionMatrix
    ext k i
    rw [Module.Basis.toMatrix_apply, Matrix.of_apply]
  rw [hmat]
  refine ⟨⟨_, frame.toMatrix (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E), ?_, ?_⟩, rfl⟩
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _
  · exact Module.Basis.toMatrix_mul_toMatrix_flip _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma frameGram_eq_transition
    (g : SmoothRiemannianMetric I M) (b : M)
    (frame : Fin (Module.finrank ℝ E) → E) :
    (Matrix.of fun i j : Fin (Module.finrank ℝ E) =>
        modelInnerAt (I := I) (M := M) g b (frame i) (frame j)) =
      (frameTransitionMatrix (E := E) frame)ᵀ *
        gramMatrixAt (I := I) (M := M) g b *
        frameTransitionMatrix (E := E) frame := by
  classical
  ext i j
  rw [Matrix.of_apply]
  rw [frame_eq_sum_chartModelBasis (E := E) frame i,
    frame_eq_sum_chartModelBasis (E := E) frame j]
  rw [modelInnerAt_bilinear_expand g b
        (fun k => frameTransitionMatrix (E := E) frame k i)
        (fun l => frameTransitionMatrix (E := E) frame l j) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E)]
  rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.transpose_apply, gramMatrixAt_apply]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma frameInnerMatrix_eq_transition
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (b : M)
    (frame : Fin (Module.finrank ℝ E) → E)
    (i j : Fin (Module.finrank ℝ E)) :
    tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b (frame i)))
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b (frame j))) =
      ((frameTransitionMatrix (E := E) frame)ᵀ *
          (Matrix.of fun k l : Fin (Module.finrank ℝ E) =>
            tensorInnerPointwise (I := I) (M := M) g r s b
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
              (TensorRSSpace.toModel
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)))) *
          frameTransitionMatrix (E := E) frame) i j := by
  classical
  have hSi : DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b (frame i) =
      ∑ k : Fin (Module.finrank ℝ E),
        frameTransitionMatrix (E := E) frame k i •
        DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k) := by
    rw [frame_eq_sum_chartModelBasis (E := E) frame i]
    unfold DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul, map_smul]
  have hTj : DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b (frame j) =
      ∑ l : Fin (Module.finrank ℝ E),
        frameTransitionMatrix (E := E) frame l j •
        DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l) := by
    rw [frame_eq_sum_chartModelBasis (E := E) frame j]
    unfold DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [map_smul, map_smul]
  rw [hSi, hTj]
  have htoM_sum : ∀ (s' : Finset (Fin (Module.finrank ℝ E)))
      (f : Fin (Module.finrank ℝ E) → TensorRSSpace r s I b)
      (c : Fin (Module.finrank ℝ E) → ℝ),
      TensorRSSpace.toModel (∑ k ∈ s', c k • f k) =
        ∑ k ∈ s', c k • TensorRSSpace.toModel (f k) := by
    intro s' f c
    classical
    induction s' using Finset.induction with
    | empty => simp [TensorRSSpace.toModel_zero]
    | insert i₀ s'' hi₀ ih =>
        rw [Finset.sum_insert hi₀, TensorRSSpace.toModel_add,
            TensorRSSpace.toModel_smul, ih, Finset.sum_insert hi₀]
  rw [htoM_sum Finset.univ
        (fun k => DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k))
        (fun k => frameTransitionMatrix (E := E) frame k i),
      htoM_sum Finset.univ
        (fun l => DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l))
        (fun l => frameTransitionMatrix (E := E) frame l j)]
  rw [tensorInnerPointwise_sum_left (I := I) (M := M) g r s b Finset.univ]
  conv_lhs =>
    rhs
    ext k
    rw [tensorInnerPointwise_sum_right (I := I) (M := M) g r s b Finset.univ]
    rw [Finset.mul_sum]
  rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Matrix.transpose_apply, Matrix.of_apply]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_eq_frameGram_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (b : M)
    (frame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (Matrix.of fun i' j' : Fin (Module.finrank ℝ E) =>
          modelInnerAt (I := I) (M := M) g b (frame i') (frame j'))⁻¹ i j *
          tensorInnerPointwise (I := I) (M := M) g r s b
            (TensorRSSpace.toModel
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b (frame i)))
            (TensorRSSpace.toModel
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b (frame j))) =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T b := by
  classical
  let Tmat : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    frameTransitionMatrix (E := E) (frame : Fin (Module.finrank ℝ E) → E)
  let Gmat : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    gramMatrixAt (I := I) (M := M) g b
  let Bmat : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun k l : Fin (Module.finrank ℝ E) =>
      tensorInnerPointwise (I := I) (M := M) g r s b
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)))
        (TensorRSSpace.toModel
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l)))
  have hG_eq : (Matrix.of fun i' j' : Fin (Module.finrank ℝ E) =>
      modelInnerAt (I := I) (M := M) g b (frame i') (frame j')) = Tmatᵀ * Gmat * Tmat :=
    frameGram_eq_transition (I := I) (M := M) g b (frame : Fin (Module.finrank ℝ E) → E)
  have hterm : ∀ i j : Fin (Module.finrank ℝ E),
      (Matrix.of fun i' j' : Fin (Module.finrank ℝ E) =>
            modelInnerAt (I := I) (M := M) g b (frame i') (frame j'))⁻¹ i j *
          tensorInnerPointwise (I := I) (M := M) g r s b
            (TensorRSSpace.toModel
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b (frame i)))
            (TensorRSSpace.toModel
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b (frame j))) =
        (Tmatᵀ * Gmat * Tmat)⁻¹ i j * (Tmatᵀ * Bmat * Tmat) i j := by
    intro i j
    rw [frameInnerMatrix_eq_transition (I := I) (M := M) g r s S T b
      (frame : Fin (Module.finrank ℝ E) → E) i j, hG_eq]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm i j))]
  unfold tensorCovDerivPointwiseInner
  have hT_unit : IsUnit Tmat := frameTransitionMatrix_isUnit (E := E) frame
  exact Matrix.sum_inv_mul_eq_sum_inv_mul_of_congruent Tmat Gmat Bmat hT_unit

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_eq_orthoFrame_diag_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (b : M)
    (frame : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (horth : ∀ i j, modelInnerAt (I := I) (M := M) g b (frame i) (frame j) =
      if i = j then (1 : ℝ) else 0) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T b =
      ∑ i : Fin (Module.finrank ℝ E),
        tensorInnerPointwise (I := I) (M := M) g r s b
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b (frame i)))
          (TensorRSSpace.toModel
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T b (frame i))) := by
  classical
  have hGframe_eq_one :
      (Matrix.of fun i' j' : Fin (Module.finrank ℝ E) =>
        modelInnerAt (I := I) (M := M) g b (frame i') (frame j')) =
        (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
    ext i j
    rw [Matrix.of_apply, horth i j, Matrix.one_apply]
  rw [← tensorCovDerivPointwiseInner_eq_frameGram_sum (I := I) (M := M) g r s S T b
    frame]
  rw [hGframe_eq_one, inv_one]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, one_mul]
  · intro j _ hji
    rw [Matrix.one_apply_ne (Ne.symm hji), zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi




end DifferentialGeometry.Analysis.Spectral.Tensor.Variational

end
