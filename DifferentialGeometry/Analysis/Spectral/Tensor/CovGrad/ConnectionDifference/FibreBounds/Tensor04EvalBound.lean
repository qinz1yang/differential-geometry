module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds

public section

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (coframeS_zero_eq_unitZeroSec)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq)

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds






variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


attribute [local instance] FibreBounds.tensorRSRiemannianNormedAddCommGroup

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensor04_component_eq_eval
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 4 I x) {n : ℕ} (e : Fin n → TangentSpace I x)
    (J : Fin 4 → Fin n) (K₀ : Fin 0 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 0 4 W n e K₀ J =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun i : Fin 4 => e (J i)) := by
  classical
  unfold fiberNormSqComponent
  rw [show ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun l : Fin 0 => g₀.inner x (e (K₀ l))) : Tensor0SSpace 0 I x) =
      coframeS (I := I) (M := M) g₀ x 0 e K₀ from rfl]
  rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g₀ x e K₀]
  rfl

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem abs_tensor04_unit_eval_le_fibreNorm_mul_sqrt
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    (W : TensorRSSpace 0 4 I x) (a b c d : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
    |Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons a (Fin.cons b (Fin.cons c ![d])))| ≤
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) := g₀.toRiemannianMetric.toCore x
  have hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g₀.toRiemannianMetric.continuousAt x
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g₀.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  let n : ℕ := Module.finrank ℝ (TangentSpace I x)
  let e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x) := stdOrthonormalBasis ℝ _
  have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g₀.inner x u v :=
    fun u v => rfl
  have hriemannianFiberNormSq : ∀ S : TensorRSSpace 0 4 I x,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 4 x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin 4 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g₀ x 0 4 S n e K J := by
    intro S
    rfl
  set vec : Fin 4 → TangentSpace I x := ![a, b, c, d] with hvec_def
  set Bcmm : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ :=
    tensor0SSpaceFiberContinuousLinearEquiv (I := I) 4 x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from W)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) with hBcmm_def
  set comp : (Fin 4 → Fin n) → ℝ :=
    fun J => Bcmm (fun i : Fin 4 => e (J i)) with hcomp_def
  have hBval : Tensor0SSpace.eval
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from W)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (Fin.cons a (Fin.cons b (Fin.cons c ![d]))) = Bcmm vec := by
    rw [hBcmm_def]
    congr 1
  rw [hBval]
  have hcompsq : (∑ J : Fin 4 → Fin n, comp J ^ 2) =
      ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2 := by
    rw [← riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g₀ 0 4 x W]
    rw [hriemannianFiberNormSq W]
    rw [Fintype.sum_unique (fun K : Fin 0 → Fin n =>
      ∑ J : Fin 4 → Fin n,
        fiberNormSqSummand (I := I) (M := M) g₀ x 0 4 W n e K J)]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [fiberNormSqSummand_eq_component_sq,
      tensor04_component_eq_eval (I := I) (M := M) g₀ x W e J (default : Fin 0 → Fin n)]
    rw [hcomp_def, hBcmm_def]
    rfl
  have hop : ‖Bcmm‖ ^ 2 ≤
      ∑ J : Fin 4 → Fin n, |Bcmm (fun i => e (J i))| ^ 2 :=
    ContinuousMultilinearMap.opNorm_sq_le_sum_sq_basisEval e Bcmm
  have hBnorm_le : ‖Bcmm‖ ≤ ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ := by
    have hsq : ‖Bcmm‖ ^ 2 ≤ ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2 := by
      calc
        ‖Bcmm‖ ^ 2 ≤ ∑ J : Fin 4 → Fin n, |Bcmm (fun i => e (J i))| ^ 2 := hop
        _ = ∑ J : Fin 4 → Fin n, comp J ^ 2 := by
          refine Finset.sum_congr rfl (fun J _ => ?_)
          rw [hcomp_def, sq_abs]
        _ = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2 := hcompsq
    exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2
  have hvec_norm : ∀ i : Fin 4,
      ‖vec i‖ = Real.sqrt (g₀.inner x (vec i) (vec i)) := by
    intro i
    have hri : (inner ℝ (vec i) (vec i) : ℝ) = ‖vec i‖ ^ 2 :=
      real_inner_self_eq_norm_sq (vec i)
    rw [hinner_eq (vec i) (vec i)] at hri
    rw [show g₀.inner x (vec i) (vec i) = ‖vec i‖ ^ 2 from hri,
      Real.sqrt_sq (norm_nonneg _)]
  calc
    |Bcmm vec| = ‖Bcmm vec‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖Bcmm‖ * ∏ i : Fin 4, ‖vec i‖ := Bcmm.le_opNorm vec
    _ ≤ ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
          ∏ i : Fin 4, Real.sqrt (g₀.inner x (vec i) (vec i)) := by
        refine mul_le_mul hBnorm_le ?_ ?_ (norm_nonneg _)
        · gcongr with i _
          exact le_of_eq (hvec_norm i)
        · exact Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
    _ = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
          Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d) := by
        rw [Fin.prod_univ_four]
        have h0 : vec 0 = a := rfl
        have h1 : vec 1 = b := rfl
        have h2 : vec 2 = c := rfl
        have h3 : vec 3 = d := rfl
        rw [h0, h1, h2, h3]
        ring




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds

end
