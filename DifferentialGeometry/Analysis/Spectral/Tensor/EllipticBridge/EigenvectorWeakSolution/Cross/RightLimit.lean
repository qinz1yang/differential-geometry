module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.AbstractChartPullCutoff
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.L2Approximation
public import DifferentialGeometry.Geometry.Connection.CovariantDerivative.CompactSupport

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (gramMatrixAt
    gramMatrixAt_apply
    gramMatrixAt_inv_mul_self
    modelInnerAt_apply
    tensorInnerPointwise
    tensorInnerPointwise_add_right
    tensorInnerPointwise_smul_right
    tensorInnerPointwise_zero_right)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.CovChartMetricGramInv


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma tensorCovDerivAt_zero_dir
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) :
    CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x (0 : E) = 0 := by
  rw [CovariantGradient.tensorCovDerivAt_def]
  exact ContinuousLinearMap.map_zero _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma gradFun_eq_gramInv_sum
    (g : SmoothRiemannianMetric I M) (ζ : C^∞⟮I, M; ℝ⟯) (x : M) :
    gradFun (I := I) g (ζ : M → ℝ) x =
      ∑ j : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E),
          (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
            mvfderiv (I := I) (ζ : M → ℝ) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
  classical
  let v : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
  let d : Fin (Module.finrank ℝ E) → ℝ := fun i =>
    mvfderiv (I := I) (ζ : M → ℝ) x (v i)
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    gramMatrixAt (I := I) (M := M) g x
  change gradFun (I := I) g (ζ : M → ℝ) x =
    ∑ j, (∑ i, G⁻¹ i j * d i) • v j
  refine (DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective
    (I := I) g x ?_).symm
  set tangentBasis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).map
      (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toLinearEquiv with
        htangentBasis
  refine tangentBasis.ext ?_
  intro k
  rw [htangentBasis, Module.Basis.map_apply]
  change DifferentialGeometry.Geometry.Metric.metricFlatLinear (I := I) g x
      (∑ j, (∑ i, G⁻¹ i j * d i) • v j) (v k) =
    DifferentialGeometry.Geometry.Metric.metricFlatLinear (I := I) g x
      (gradFun (I := I) g (ζ : M → ℝ) x) (v k)
  have hgrad_k : DifferentialGeometry.Geometry.Metric.metricFlatLinear (I := I) g x
      (gradFun (I := I) g (ζ : M → ℝ) x) (v k) = d k := by
    dsimp only [d]
    rw [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply,
      DifferentialGeometry.Analysis.Calculus.Manifold.mvfderiv_apply_scalar]
    exact inner_gradFun (I := I) g (ζ : M → ℝ) x (v k)
  have hrhs_k : DifferentialGeometry.Geometry.Metric.metricFlatLinear (I := I) g x
      (∑ j, (∑ i, G⁻¹ i j * d i) • v j) (v k) =
      ∑ j, (∑ i, G⁻¹ i j * d i) * G j k := by
    dsimp only [v, G]
    rw [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply, map_sum, sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, smul_apply, smul_eq_mul, gramMatrixAt_apply, modelInnerAt_apply]
  have hgram (i : Fin (Module.finrank ℝ E)) :
      (∑ j, G⁻¹ i j * G j k) =
        (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) i k := by
    have hentry := congrFun
      (congrFun (gramMatrixAt_inv_mul_self (I := I) (M := M) g x) i) k
    simpa only [G, Matrix.mul_apply] using hentry
  calc
    DifferentialGeometry.Geometry.Metric.metricFlatLinear (I := I) g x
        (∑ j, (∑ i, G⁻¹ i j * d i) • v j) (v k)
        = ∑ j, (∑ i, G⁻¹ i j * d i) * G j k := hrhs_k
    _ = ∑ j, ∑ i, d i * (G⁻¹ i j * G j k) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_assoc, mul_left_comm]
    _ = ∑ i, d i * (∑ j, G⁻¹ i j * G j k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    _ = ∑ i, d i *
        (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) i k := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hgram i]
    _ = d k := by
      rw [Finset.sum_eq_single k]
      · rw [Matrix.one_apply_eq, mul_one]
      · intro i _ hik
        rw [Matrix.one_apply_ne hik, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    _ = DifferentialGeometry.Geometry.Metric.metricFlatLinear (I := I) g x
        (gradFun (I := I) g (ζ : M → ℝ) x) (v k) := hgrad_k.symm

noncomputable def covDerivHomSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    Π x : M, TangentSpace I x →L[ℝ] TensorRSSpace r s I x :=
  fun x => tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
    (fun y : M => S.toSection y) x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covDerivHomSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) (v : TangentSpace I x) :
    covDerivHomSection (I := I) (M := M) g r s S x v =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) := by
  rw [CovariantGradient.tensorCovDerivAt_def,
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma covDerivHomSection_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        (⟨x, covDerivHomSection (I := I) (M := M) g r s S x⟩ :
          TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
            fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y)) := by
  classical
  set covLC := tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
    with hcovLC
  have hcovLC_inst : CovariantDerivative.ContMDiffCovariantDerivative covLC ∞ :=
    inferInstance
  have hop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M => (⟨x, covLC.toFun (fun y : M => S.toSection y) x⟩ :
        TotalSpace (E →L[ℝ] TensorRSModel r s ℝ E)
          fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r s I y)) Set.univ :=
    hcovLC_inst.contMDiff.contMDiff (σ := fun y : M => S.toSection y)
      (S.toSection.contMDiff.contMDiffOn)
  rw [← contMDiffOn_univ]
  exact hop

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma covDerivAlong_section_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        (⟨x, CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))⟩ :
          TotalSpace (TensorRSModel r s ℝ E)
            fun y : M => TensorRSSpace r s I y)) := by
  have hϕ := covDerivHomSection_contMDiff (I := I) (M := M) g r s S
  have hv : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => (⟨x, V x⟩ :
        TotalSpace E (TangentSpace I : M → Type _))) :=
    V.contMDiff
  simpa only [covDerivHomSection_apply] using ContMDiff.clm_bundle_apply hϕ hv

noncomputable def covDerivAlongSection
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯ :=
  letI : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  letI : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  letI : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  letI : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  (ContMDiffSection.mk
      (fun x : M => CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x)))
      (covDerivAlong_section_contMDiff (I := I) (M := M) g r s S V) :
    Cₛ^∞⟮I; TensorRSModel r s ℝ E,
      (fun x : M => TensorRSSpace r s I x)⟯)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covDerivAlongSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivAlongSection (I := I) (M := M) g r s S V x =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x)) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covDerivAlongSection_toModel_eq_zero_off_tsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hx : x ∉ tsupport S.toFun) :
    TensorRSSpace.toModel
      (covDerivAlongSection (I := I) (M := M) g r s S V x) = 0 := by
  rw [covDerivAlongSection_apply,
    CovariantGradient.tensorCovDerivAt_eq_zero_off_tsupport (I := I) (M := M) g r s S hx
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x)),
    TensorRSSpace.toModel_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covDerivAlongSection_eq_tensorRSCovariantDerivative
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivAlongSection (I := I) (M := M) g r s S V x =
      TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => S.toSection y) x (V x) := by
  rw [covDerivAlongSection_apply, CovariantGradient.tensorCovDerivAt_def]
  exact congrArg
    (fun v : TangentSpace I x =>
      TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
        (fun y : M => S.toSection y) x v)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply (V x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
lemma covDerivAlongSection_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    HasCompactSupport
      (fun x : M => TensorRSSpace.toModel
        (covDerivAlongSection (I := I) (M := M) g r s S V x)) := by
  classical
  have hS_supp : Function.support (fun x : M => TensorRSSpace.toModel (S.toSection x)) =
      {x : M | S.toSection x ≠ 0} := by
    ext x
    simp only [Function.mem_support, ne_eq]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
      simpa [TensorRSSpace.toModel_zero] using hmodel
  have hS_compact : IsCompact (closure {x : M | S.toSection x ≠ 0}) := by
    rw [← hS_supp]
    simpa [HasCompactSupport, tsupport, SmoothCcTensor.toFun] using S.hasCompactSupport
  have hsupp : Function.support
      (fun x : M => TensorRSSpace.toModel
        (covDerivAlongSection (I := I) (M := M) g r s S V x)) =
      {x : M | TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g) (fun y : M => S.toSection y) x (V x) ≠ 0} := by
    ext x
    simp only [Function.mem_support, ne_eq, covDerivAlongSection_eq_tensorRSCovariantDerivative]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
      simpa [TensorRSSpace.toModel_zero] using hmodel
  rw [HasCompactSupport, tsupport, hsupp]
  exact hS_compact.of_isClosed_subset isClosed_closure
    (covariantDerivativeAlong_tsupport_subset
      (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g))
      V S.toSection)

noncomputable def covDerivAlong
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothCcTensor g r s where
  toSection := covDerivAlongSection (I := I) (M := M) g r s S V
  hasCompactSupport :=
    covDerivAlongSection_hasCompactSupport (I := I) (M := M) g r s S V

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
lemma covDerivAlong_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (covDerivAlong (I := I) (M := M) g r s S V).toSection x =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
lemma covDerivAlong_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (covDerivAlong (I := I) (M := M) g r s S V).toFun x =
      TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))) := by
  rw [SmoothCcTensor.toFun_apply, covDerivAlong_toSection_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
lemma covDerivAlong_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tsupport (covDerivAlong (I := I) (M := M) g r s S V).toFun ⊆
      tsupport S.toFun := by
  classical
  have hS_supp : Function.support (fun x : M => TensorRSSpace.toModel (S.toSection x)) =
      {x : M | S.toSection x ≠ 0} := by
    ext x
    simp only [Function.mem_support, ne_eq]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
      simpa [TensorRSSpace.toModel_zero] using hmodel
  have hcov_supp : Function.support
      (covDerivAlong (I := I) (M := M) g r s S V).toFun =
      {x : M | TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g) (fun y : M => S.toSection y) x (V x) ≠ 0} := by
    ext x
    rw [Function.mem_support]
    rw [covDerivAlong_toFun_apply]
    rw [show TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))) =
        TensorRSSpace.toModel
          (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
            (fun y : M => S.toSection y) x (V x)) from by
      rw [CovariantGradient.tensorCovDerivAt_def]
      exact congrArg
        (fun v : TangentSpace I x =>
          TensorRSSpace.toModel
            (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
              (fun y : M => S.toSection y) x v))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply (V x))]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
      simpa [TensorRSSpace.toModel_zero] using hmodel
  rw [tsupport, tsupport]
  change closure (Function.support (covDerivAlong (I := I) (M := M) g r s S V).toFun) ⊆
    closure (Function.support (fun x : M => TensorRSSpace.toModel (S.toSection x)))
  rw [hS_supp, hcov_supp]
  exact covariantDerivativeAlong_tsupport_subset
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g))
    V S.toSection

noncomputable def covDerivAlongGrad
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (ζ : C^∞⟮I, M; ℝ⟯) :
    SmoothCcTensor g r s :=
  covDerivAlong (I := I) (M := M) g r s S
    (gradG (I := I) g ζ)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
lemma covDerivAlongGrad_toSection_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (ζ : C^∞⟮I, M; ℝ⟯) (x : M) :
    (covDerivAlongGrad (I := I) (M := M) g r s S ζ).toSection x =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (gradFun (I := I) g (ζ : M → ℝ) x)) := by
  rw [covDerivAlongGrad, covDerivAlong_toSection_apply, grad_g_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
lemma covDerivAlongGrad_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (ζ : C^∞⟮I, M; ℝ⟯) (x : M) :
    (covDerivAlongGrad (I := I) (M := M) g r s S ζ).toFun x =
      TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (gradFun (I := I) g (ζ : M → ℝ) x))) := by
  rw [SmoothCcTensor.toFun_apply, covDerivAlongGrad_toSection_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
lemma covDerivAlongGrad_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (ζ : C^∞⟮I, M; ℝ⟯) :
    tsupport (covDerivAlongGrad (I := I) (M := M) g r s S ζ).toFun ⊆
      tsupport ((ζ : C^∞⟮I, M; ℝ⟯) : M → ℝ) := by
  classical
  have hcov_supp : Function.support
      (covDerivAlongGrad (I := I) (M := M) g r s S ζ).toFun =
      {x : M | TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s
        (leviCivitaConnection (I := I) g) (fun y : M => S.toSection y) x
          (gradFun (I := I) g (ζ : M → ℝ) x) ≠ 0} := by
    ext x
    rw [Function.mem_support, covDerivAlongGrad_toFun_apply]
    rw [show TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (gradFun (I := I) g (ζ : M → ℝ) x))) =
        TensorRSSpace.toModel
          (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
            (fun y : M => S.toSection y) x (gradFun (I := I) g (ζ : M → ℝ) x)) from by
      rw [CovariantGradient.tensorCovDerivAt_def]
      exact congrArg
        (fun v : TangentSpace I x =>
          TensorRSSpace.toModel
            (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
              (fun y : M => S.toSection y) x v))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply
          (gradFun (I := I) g (ζ : M → ℝ) x))]
    constructor
    · intro hx hzero
      exact hx (by rw [hzero, TensorRSSpace.toModel_zero])
    · intro hx hmodel
      apply hx
      apply (show Function.Injective (fun T : TensorRSSpace _ _ I _ => TensorRSSpace.toModel T) from
    (tensorRSSpaceContinuousLinearEquiv (I := I) _ _ _).injective)
      simpa [TensorRSSpace.toModel_zero] using hmodel
  rw [tsupport, hcov_supp]
  exact covariantDerivativeAlong_gradient_tsupport_subset
    (TensorNabla.TensorRS.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g))
    S.toSection g ζ

private noncomputable def tensorInnerPointwiseRightHom
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : TensorRSModel r s ℝ E) :
    TensorRSModel r s ℝ E →+ ℝ where
  toFun := fun T => tensorInnerPointwise (I := I) (M := M) g r s x A T
  map_zero' := tensorInnerPointwise_zero_right (I := I) (M := M) g r s x A
  map_add' := tensorInnerPointwise_add_right (I := I) (M := M) g r s x A

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_sum_sum_right
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (A : TensorRSModel r s ℝ E)
    (T : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      TensorRSModel r s ℝ E) :
    tensorInnerPointwise (I := I) (M := M) g r s x A
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T i j) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          tensorInnerPointwise (I := I) (M := M) g r s x A (T i j) := by
  classical
  have h := map_sum (tensorInnerPointwiseRightHom (I := I) (M := M) g r s x A)
    (fun i => ∑ j : Fin (Module.finrank ℝ E), T i j) Finset.univ
  rw [show tensorInnerPointwise (I := I) (M := M) g r s x A
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T i j) =
      tensorInnerPointwiseRightHom (I := I) (M := M) g r s x A
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), T i j) from rfl]
  rw [h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact map_sum (tensorInnerPointwiseRightHom (I := I) (M := M) g r s x A)
    (fun j => T i j) Finset.univ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma gramInv_sum_covDeriv_eq_covDerivAlongGrad
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (S : SmoothCcTensor g r s) (x : M) :
    ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
            mvfderiv (I := I) (ζ : M → ℝ) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
            TensorRSSpace.toModel
              (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) =
      (covDerivAlongGrad (I := I) (M := M) g r s S ζ).toFun x := by
  classical
  set D : E →L[ℝ] TensorRSSpace r s I x :=
    (tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)
      (fun y : M => S.toSection y) x).comp
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap
      with hD
  set toM : TensorRSSpace r s I x ≃L[ℝ] TensorRSModel r s ℝ E :=
    tensorRSSpaceContinuousLinearEquiv (I := I) r s x with htoM
  have hcov : ∀ v : E,
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x v = D v := fun v => rfl
  have hgoal_rhs :
      (covDerivAlongGrad (I := I) (M := M) g r s S ζ).toFun x =
        toM (D (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (gradFun (I := I) g (ζ : M → ℝ) x))) := by
    rw [covDerivAlongGrad_toFun_apply, hcov]
    rfl
  rw [hgoal_rhs]
  have htoModel_cov : ∀ j : Fin (Module.finrank ℝ E),
      TensorRSSpace.toModel
        (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) =
        toM (D ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
    intro j
    rw [hcov]
    rfl
  have hlhs :
      ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
              mvfderiv (I := I) (ζ : M → ℝ) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
              TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) =
        toM (D (∑ j : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E),
            (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
              mvfderiv (I := I) (ζ : M → ℝ) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
    calc ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
              mvfderiv (I := I) (ζ : M → ℝ) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
              TensorRSSpace.toModel
                (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))
        = ∑ j : Fin (Module.finrank ℝ E),
            ∑ i : Fin (Module.finrank ℝ E),
              ((gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
                mvfderiv (I := I) (ζ : M → ℝ) x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
                toM (D ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [htoModel_cov j]
      _ = ∑ j : Fin (Module.finrank ℝ E),
            toM (D ((∑ i : Fin (Module.finrank ℝ E),
              (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
                mvfderiv (I := I) (ζ : M → ℝ) x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_smul D, map_smul toM, Finset.sum_smul]
      _ = toM (D (∑ j : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E),
              (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
                mvfderiv (I := I) (ζ : M → ℝ) x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))) •
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)) := by
          rw [map_sum D, map_sum toM]
  rw [hlhs]
  have hgradModel := congrArg
    (tangentSpaceModelContinuousLinearEquiv (I := I) x)
    (gradFun_eq_gramInv_sum (I := I) g ζ x)
  simp only [map_sum, map_smul,
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).apply_symm_apply]
    at hgradModel
  rw [← hgradModel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem tensorCovDerivCrossRight_eq_tensorInnerPointwise_grad
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) (x : M) :
    CovGrad.Product.tensorCovDerivCrossRight (I := I) (M := M) g r s ζ w S x =
      tensorInnerPointwise (I := I) (M := M) g r s x
        (w.toFun x)
        ((covDerivAlongGrad (I := I) (M := M) g r s S ζ).toFun x) := by
  classical
  rw [CovGrad.Product.tensorCovDerivCrossRight_def]
  rw [← gramInv_sum_covDeriv_eq_covDerivAlongGrad (I := I) (M := M) g r s ζ S x]
  rw [tensorInnerPointwise_sum_sum_right]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [tensorInnerPointwise_smul_right]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem tensorCovDerivCrossRight_integral_eq_innerLow
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (w S : SmoothCcTensor g r s) :
    ∫ x, CovGrad.Product.tensorCovDerivCrossRight (I := I) (M := M) g r s ζ w S x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ⟪(w : Integration.L2.Hilbert.TensorL2 r s g),
        ((covDerivAlongGrad (I := I) (M := M) g r s S ζ :
          SmoothCcTensor g r s) : Integration.L2.Hilbert.TensorL2 r s g)⟫_ℝ := by
  rw [UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def w
      (covDerivAlongGrad (I := I) (M := M) g r s S ζ),
    Integration.L2.Pairing.tensorL2Inner]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro x
  exact tensorCovDerivCrossRight_eq_tensorInnerPointwise_grad
    (I := I) (M := M) g r s ζ w S x

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorCovDerivCrossRight_integral_eq_chartPull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (w S : SmoothCcTensor g r s) :
    ∫ x, CovGrad.Product.tensorCovDerivCrossRight (I := I) (M := M) g r s
          (chartAtlasPOU I M α) w S x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        Elliptic.densityOnEuclid (I := I) g α y *
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                  (w : Integration.L2.Hilbert.TensorL2 r s g) α P :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y *
              Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s
                (covDerivAlongGrad (I := I) (M := M) g r s S
                  (chartAtlasPOU I M α)) α Q y)
        ∂(volume : Measure EuclN) := by
  rw [tensorCovDerivCrossRight_integral_eq_innerLow (I := I) (M := M) g r s
    (chartAtlasPOU I M α) w S]
  exact tensorL2Inner_cutoff_chartKernelSupported_pull (I := I) (M := M)
    g r s α (w : Integration.L2.Hilbert.TensorL2 r s g)
    (covDerivAlongGrad (I := I) (M := M) g r s S (chartAtlasPOU I M α))
    (covDerivAlongGrad_tsupport_subset (I := I) (M := M) g r s S
      (chartAtlasPOU I M α))

theorem tensorL2_eigenvectorSmoothApprox_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    Filter.Tendsto
      (fun n => (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) : Integration.L2.Hilbert.TensorL2 r s g))
      atTop
      (𝓝 (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
        (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))) := by
  have h_clm :=
    ((Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous.tendsto _).comp
      (ChartPartial.eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  refine h_clm.congr ?_
  intro n
  rw [Function.comp_apply,
    Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe (I := I) (M := M) g r s
      (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n)]

def crossRightLimitComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : CompIdx E r s) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  tensorL2ChartComponentCutoff (I := I) (M := M) g r s
    (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
      (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
    α P

theorem crossRightComponent_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : CompIdx E r s) :
    Filter.Tendsto
      (fun n => tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) : Integration.L2.Hilbert.TensorL2 r s g)
        α P)
      atTop
      (𝓝 (crossRightLimitComponent (I := I) (M := M)
        g r s i α P)) := by
  have h_clm :=
    ((tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s
        α P).continuous.tendsto _).comp
      (tensorL2_eigenvectorSmoothApprox_tendsto
        (I := I) (M := M) g r s i)
  simp only [Function.comp_def, tensorL2ChartComponentCutoffCLM_apply] at h_clm
  exact h_clm

theorem tensorCovDerivCrossRight_integral_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (S : SmoothCcTensor g r s) :
    Filter.Tendsto
      (fun n => ∫ x, CovGrad.Product.tensorCovDerivCrossRight (I := I) (M := M) g r s
          (chartAtlasPOU I M α)
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor
          S x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g))
      atTop
      (𝓝 (⟪Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i),
          ((covDerivAlongGrad (I := I) (M := M) g r s S (chartAtlasPOU I M α) :
            SmoothCcTensor g r s) : Integration.L2.Hilbert.TensorL2 r s g)⟫_ℝ)) := by
  have h_clm :=
    ((innerSL ℝ
        ((covDerivAlongGrad (I := I) (M := M) g r s S (chartAtlasPOU I M α) :
          SmoothCcTensor g r s) :
          Integration.L2.Hilbert.TensorL2 r s g)).continuous.tendsto _).comp
      (tensorL2_eigenvectorSmoothApprox_tendsto
        (I := I) (M := M) g r s i)
  simp only [Function.comp_def, innerSL_apply_apply] at h_clm
  rw [real_inner_comm]
  refine h_clm.congr ?_
  intro n
  rw [tensorCovDerivCrossRight_integral_eq_innerLow (I := I) (M := M) g r s
    (chartAtlasPOU I M α)
    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor S,
    real_inner_comm]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross

end
