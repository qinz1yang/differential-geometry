module

public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.EvaluationBound

@[expose] public section

noncomputable section

open Bundle Manifold Set ContinuousLinearMap
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def metricCovectorCLM
    (g : SmoothRiemannianMetric I M) (x : M) (a : TangentSpace I x) :
    E →L[ℝ] ℝ :=
  (g.inner x a).comp
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
@[simp] private lemma metricCovectorCLM_apply
    (g : SmoothRiemannianMetric I M) (x : M) (a : TangentSpace I x) (v : E) :
    metricCovectorCLM (I := I) (M := M) g x a v =
      g.inner x a ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) := rfl

noncomputable def flatTensor
    (g : SmoothRiemannianMetric I M) (x : M) (r : ℕ)
    (a : Fin r → TangentSpace I x) : Tensor0SSpace r I x :=
  Tensor0SSpace.ofModel
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin r) ℝ).compContinuousLinearMap
      (fun i : Fin r => metricCovectorCLM (I := I) (M := M) g x (a i)))

omit [FiniteDimensional ℝ E] in
lemma flatTensor_eval
    (g : SmoothRiemannianMetric I M) (x : M) (r : ℕ)
    (a : Fin r → TangentSpace I x) (v : Fin r → TangentSpace I x) :
    Tensor0SSpace.eval (flatTensor (I := I) (M := M) g x r a) v =
      ∏ i : Fin r, g.inner x (a i) (v i) := by
  rw [flatTensor, Tensor0SSpace.eval_ofModel]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

omit [FiniteDimensional ℝ E] in
private lemma sum_coeff_sq
    (g : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (hpars : ∀ v : TangentSpace I x, ∑ k : Fin n, g.inner x (e k) v ^ 2 = g.inner x v v)
    {r : ℕ} (a : Fin r → TangentSpace I x) :
    (∑ K : Fin r → Fin n,
      (∏ i : Fin r, g.inner x (a i) (e (K i))) ^ 2) =
        ∏ i : Fin r, g.inner x (a i) (a i) := by
  classical
  rw [show (∑ K : Fin r → Fin n,
      (∏ i : Fin r, g.inner x (a i) (e (K i))) ^ 2) =
    ∑ K : Fin r → Fin n,
      ∏ i : Fin r, g.inner x (a i) (e (K i)) ^ 2 from by
        refine Finset.sum_congr rfl (fun K _ => ?_)
        rw [Finset.prod_pow]]
  calc
    (∑ K : Fin r → Fin n,
      ∏ i : Fin r, g.inner x (a i) (e (K i)) ^ 2) =
        ∏ i : Fin r, ∑ k : Fin n, g.inner x (a i) (e k) ^ 2 := by
          classical
          simpa using
            (Finset.prod_univ_sum (fun _ : Fin r => (Finset.univ : Finset (Fin n)))
              (fun i k => g.inner x (a i) (e k) ^ 2)).symm
    _ = ∏ i : Fin r, g.inner x (a i) (a i) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          calc
            ∑ k : Fin n, g.inner x (a i) (e k) ^ 2 =
                ∑ k : Fin n, g.inner x (e k) (a i) ^ 2 := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [g.symm x (a i) (e k)]
            _ = g.inner x (a i) (a i) := hpars (a i)

lemma normSq0S_flatTensor
    (g : SmoothRiemannianMetric I M) (x : M) (r : ℕ)
    (a : Fin r → TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x r (flatTensor (I := I) (M := M) g x r a) =
      ∏ i : Fin r, g.inner x (a i) (a i) := by
  classical
  obtain ⟨n, e, bse, _hn, hbse, horth, hpars, _hrepr, _hsum⟩ :=
    OrthonormalFrame.exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  have horthB : ∀ i j : Fin n,
      g.inner x (bse i) (bse j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hbse i, hbse j]
    exact horth i j
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x bse DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g bse horthB
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x r bse hinv]
  have hcomp : ∀ K : Fin r → Fin n,
      Coordinates.component0S (I := I) bse (flatTensor (I := I) (M := M) g x r a) K =
        ∏ i : Fin r, g.inner x (a i) (bse (K i)) := by
    intro K
    rw [Coordinates.component0S_apply]
    change Tensor0SSpace.eval (flatTensor (I := I) (M := M) g x r a)
      (fun i => bse (K i)) = ∏ i : Fin r, g.inner x (a i) (bse (K i))
    rw [flatTensor_eval]
  simp only [hcomp]
  exact sum_coeff_sq (I := I) (M := M) g x (fun i => bse i)
    (by simpa only [hbse] using hpars) a

lemma flatTensor_one_eq_g0FlatCLM
    (g : SmoothRiemannianMetric I M) (x : M) (d : TangentSpace I x) :
    flatTensor (I := I) (M := M) g x 1 (fun _ : Fin 1 => d) =
      g0FlatCLM (I := I) g x d := by
  apply tensor0SSpace_ext 1 x
  intro v
  change Tensor0SSpace.eval (flatTensor (I := I) (M := M) g x 1 (fun _ : Fin 1 => d)) v =
    Tensor0SSpace.eval (g0FlatCLM (I := I) g x d) v
  rw [flatTensor_eval, Tensor0SSpace.eval_eq]
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    fin_cases i
    rfl
  rw [hv, DifferentialGeometry.Geometry.Metric.g0FlatCLM_apply, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent_apply, Fin.prod_univ_one]
  rfl

theorem abs_tensor_flat_eval_le_fibreNorm_mul_prod_sqrt
    (g : SmoothRiemannianMetric I M) (x : M) {r s : ℕ}
    (W : TensorRSSpace r s I x)
    (a : Fin r → TangentSpace I x) (v : Fin s → TangentSpace I x) :
    |Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from W)
          (flatTensor (I := I) (M := M) g x r a))
        (fun j : Fin s => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))| ≤
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r s x W) *
        (∏ i : Fin r, Real.sqrt (g.inner x (a i) (a i))) *
        (∏ j : Fin s, Real.sqrt (g.inner x (v j) (v j))) := by
  have h := abs_tensorRS_eval_le_fiberNorm_mul (I := I) (M := M) g x W
    (flatTensor (I := I) (M := M) g x r a) v
  rw [normSq0S_flatTensor] at h
  rw [Real.sqrt_prod Finset.univ
    (fun i _ => metric_inner_self_nonneg (I := I) (M := M) g x (a i))] at h
  rw [Tensor0SSpace.toModel_apply_tangent]
  exact h

end DifferentialGeometry

end
