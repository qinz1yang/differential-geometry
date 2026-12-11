module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.ContinuousOn
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Defs
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Riemannian
public import DifferentialGeometry.Analysis.Matrix.Continuity
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner
  (gramMatrixAt
    gramMatrixAt_inv_isHermitian
    gramMatrixAt_inv_posSemidef
    tensorInnerPointwise
    tensorInnerPointwise_add_left
    tensorInnerPointwise_add_right
    tensorInnerPointwise_nonneg
    tensorInnerPointwise_smul_left
    tensorInnerPointwise_smul_right
    tensorInnerPointwise_symm
    tensorInnerPointwise_zero_left
    tensorInnerPointwise_zero_right)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Variational




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorCovDerivPointwiseInner
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
      tensorInnerPointwise (I := I) (M := M) g r s x
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))
        (TensorRSSpace.toModel
          (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j)))

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j *
          tensorInnerPointwise (I := I) (M := M) g r s x
            (TensorRSSpace.toModel
              (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)))
            (TensorRSSpace.toModel
              (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s T x
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) j))) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s T S x := by
  unfold tensorCovDerivPointwiseInner
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  have hG : (gramMatrixAt (I := I) (M := M) g x)⁻¹ j i =
      (gramMatrixAt (I := I) (M := M) g x)⁻¹ i j := by
    have hherm := gramMatrixAt_inv_isHermitian (I := I) (M := M) g x
    have := hherm.apply i j
    simpa [star_trivial] using this
  rw [hG]
  rw [tensorInnerPointwise_symm]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_add_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ T : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s (S₁ + S₂) T x =
      tensorCovDerivPointwiseInner (I := I) (M := M) g r s S₁ T x +
        tensorCovDerivPointwiseInner (I := I) (M := M) g r s S₂ T x := by
  unfold tensorCovDerivPointwiseInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hAdd : CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s (S₁ + S₂) x
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
      CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S₁ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) +
        CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S₂ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) :=
    CovariantGradient.tensorCovDerivAt_add (I := I) (M := M) g r s S₁ S₂ x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
  rw [hAdd, TensorRSSpace.toModel_add, tensorInnerPointwise_add_left]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_smul_left
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S T : SmoothCcTensor g r s) (x : M) :
    tensorCovDerivPointwiseInner (I := I) (M := M) g r s (c • S) T x =
      c * tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x := by
  unfold tensorCovDerivPointwiseInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  have hSmul : CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s (c • S) x
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
      c • CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) :=
    CovariantGradient.tensorCovDerivAt_smul (I := I) (M := M) g r s c S x ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)
  rw [hSmul, TensorRSSpace.toModel_smul, tensorInnerPointwise_smul_left]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
lemma tensorCovDerivPointwiseInner_nonneg
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (x : M) :
    0 ≤ tensorCovDerivPointwiseInner (I := I) (M := M) g r s S S x := by
  classical
  let n := Module.finrank ℝ E
  let Ginv : Matrix (Fin n) (Fin n) ℝ :=
    (gramMatrixAt (I := I) (M := M) g x)⁻¹
  have hGinv : Ginv.PosSemidef := by
    simpa [Ginv] using gramMatrixAt_inv_posSemidef (I := I) (M := M) g x
  let v : Fin n → TensorRSModel r s ℝ E := fun i =>
    TensorRSSpace.toModel
      (CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S x
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))
  let B : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j =>
      tensorInnerPointwise (I := I) (M := M) g r s x (v i) (v j)
  have hsum_left : ∀ (A : Finset (Fin n)) (a : Fin n → ℝ)
      (φ : Fin n → TensorRSModel r s ℝ E) (T : TensorRSModel r s ℝ E),
      tensorInnerPointwise (I := I) (M := M) g r s x
          (∑ i ∈ A, a i • φ i) T =
        ∑ i ∈ A, a i *
          tensorInnerPointwise (I := I) (M := M) g r s x (φ i) T := by
    intro A a φ T
    induction A using Finset.induction with
    | empty => simp [tensorInnerPointwise_zero_left]
    | insert i A hi ih =>
        rw [Finset.sum_insert hi, tensorInnerPointwise_add_left,
          tensorInnerPointwise_smul_left, ih, Finset.sum_insert hi]
  have hsum_right : ∀ (A : Finset (Fin n))
      (T : TensorRSModel r s ℝ E) (φ : Fin n → TensorRSModel r s ℝ E)
      (a : Fin n → ℝ),
      tensorInnerPointwise (I := I) (M := M) g r s x T
          (∑ j ∈ A, a j • φ j) =
        ∑ j ∈ A, a j *
          tensorInnerPointwise (I := I) (M := M) g r s x T (φ j) := by
    intro A T φ a
    induction A using Finset.induction with
    | empty => simp [tensorInnerPointwise_zero_right]
    | insert j A hj ih =>
        rw [Finset.sum_insert hj, tensorInnerPointwise_add_right,
          tensorInnerPointwise_smul_right, ih, Finset.sum_insert hj]
  have hB : B.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · exact Matrix.IsHermitian.ext fun i j => by
        simp only [B, Matrix.of_apply, star_trivial]
        exact tensorInnerPointwise_symm (I := I) (M := M) g r s x (v j) (v i)
    · intro y
      have hdot : star y ⬝ᵥ (B *ᵥ y) =
          ∑ i : Fin n, ∑ j : Fin n,
            y i * y j *
              tensorInnerPointwise (I := I) (M := M) g r s x (v i) (v j) := by
        simp only [dotProduct, Matrix.mulVec, B, Matrix.of_apply, star_trivial,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ring
      have hinner : tensorInnerPointwise (I := I) (M := M) g r s x
          (∑ i : Fin n, y i • v i) (∑ j : Fin n, y j • v j) =
          ∑ i : Fin n, ∑ j : Fin n,
            y i * y j *
              tensorInnerPointwise (I := I) (M := M) g r s x (v i) (v j) := by
        rw [hsum_left Finset.univ y v (∑ j : Fin n, y j • v j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum_right Finset.univ (v i) v y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hdot, ← hinner]
      exact tensorInnerPointwise_nonneg (I := I) (M := M) g r s x _
  have h := Matrix.sum_posSemidef_mul_posSemidef_nonneg hGinv hB
  simpa [tensorCovDerivPointwiseInner, Ginv, B, v] using h

noncomputable def tensorH1Inner
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) : ℝ :=
  Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T.toFun +
    ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
lemma tensorH1Inner_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : SmoothCcTensor g r s) :
    tensorH1Inner (I := I) (M := M) g r s S T =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s S.toFun T.toFun +
        ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s S T x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.Variational

end
