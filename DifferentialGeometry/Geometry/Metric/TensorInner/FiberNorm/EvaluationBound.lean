module

public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import Mathlib.Analysis.SpecialFunctions.Sqrt

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem abs_tensorRS_eval_le_fiberNorm_mul
    (g : SmoothRiemannianMetric I M) (x : M) {r s : ℕ}
    (W : TensorField.TensorRSSpace r s I x) (α : TensorField.Tensor0SSpace r I x)
    (v : Fin s → TangentSpace I x) :
    |TensorField.Tensor0SSpace.eval (W α) v| ≤
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r s x W) *
      Real.sqrt (normSq0S (I := I) g x r α) *
      ∏ j, Real.sqrt (g.inner x (v j) (v j)) := by
  classical
  obtain ⟨n, e, bse, _hn, hbse, horth, hpars, _hexpand, hnorm⟩ :=
    OrthonormalFrame.exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g r s x
  let a : (Fin r → Fin n) → ℝ := fun K => α (fun k => e (K k))
  let c : (Fin s → Fin n) → ℝ := fun J => ∏ j, g.inner x (e (J j)) (v j)
  let comp : (Fin r → Fin n) × (Fin s → Fin n) → ℝ :=
    fun p => fiberNormSqComponent (I := I) (M := M) g x r s W n e p.1 p.2
  let coef : (Fin r → Fin n) × (Fin s → Fin n) → ℝ := fun p => a p.1 * c p.2
  have hvalue : TensorField.Tensor0SSpace.eval (W α) v = ∑ p, coef p * comp p := by
    have hWexp := OrthonormalFrame.tensorRS_dualFrame_expansion (I := I) (M := M) g x r s e bse hbse horth W
    conv_lhs => rw [hWexp]
    rw [sum_apply]
    simp only [sum_apply, smul_apply, OrthonormalFrame.dualTensorFrameRS_apply, TensorField.Tensor0SSpace.eval_eq,
      OrthonormalFrame.coframeS_apply, OrthonormalFrame.tensorEvalAtFrame_apply, comp, coef, a, c, smul_eq_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K _ => ?_
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  have hcomp : ∑ p, comp p ^ 2 = riemannianFiberNormSq (I := I) (M := M) g r s x W := by
    rw [hnorm W]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K _ => ?_
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [fiberNormSqSummand_eq_component_sq]
  have horthB : ∀ i j : Fin n,
      g.inner x (bse i) (bse j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [hbse i, hbse j]
    exact horth i j
  have hinv : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x bse Tensor0S.Coordinates.identityInvMetric :=
    Tensor0S.Coordinates.metricInverseInBasis_identity_of_orthonormal (I := I) g bse horthB
  have ha : ∑ K, a K ^ 2 = normSq0S (I := I) g x r α := by
    rw [Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x r bse hinv]
    simp only [a, TensorField.Coordinates.component0S]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [show (fun a : Fin r => bse (K a)) = fun a : Fin r => e (K a) from by
      funext a
      rw [hbse]]
  have hc : ∑ J, c J ^ 2 = ∏ j, g.inner x (v j) (v j) := by
    rw [show (∑ J : Fin s → Fin n, c J ^ 2) =
        ∑ J ∈ Fintype.piFinset (fun _ : Fin s => (Finset.univ : Finset (Fin n))),
          ∏ j, g.inner x (e (J j)) (v j) ^ 2 from by
      rw [Fintype.piFinset_univ]
      simp only [c, Finset.prod_pow]]
    rw [← Finset.prod_univ_sum (fun _ : Fin s => (Finset.univ : Finset (Fin n)))
      (fun j k => g.inner x (e k) (v j) ^ 2)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact hpars (v j)
  have hcoef : ∑ p, coef p ^ 2 = (∑ K, a K ^ 2) * (∑ J, c J ^ 2) := by
    rw [Fintype.sum_prod_type]
    simp only [coef, mul_pow]
    rw [Finset.sum_mul_sum]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coef comp
  have hsq : (∑ p, coef p * comp p) ^ 2 ≤
      riemannianFiberNormSq (I := I) (M := M) g r s x W *
        (normSq0S (I := I) g x r α * ∏ j, g.inner x (v j) (v j)) := by
    calc
      (∑ p, coef p * comp p) ^ 2
          ≤ (∑ p, coef p ^ 2) * ∑ p, comp p ^ 2 := hCS
      _ = (∑ K, a K ^ 2) * (∑ J, c J ^ 2) *
            riemannianFiberNormSq (I := I) (M := M) g r s x W := by
          rw [hcoef, hcomp]
      _ = riemannianFiberNormSq (I := I) (M := M) g r s x W *
            (normSq0S (I := I) g x r α * ∏ j, g.inner x (v j) (v j)) := by
          rw [ha, hc]; ring
  have hWnn : 0 ≤ riemannianFiberNormSq (I := I) (M := M) g r s x W :=
    riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x W
  have hAnn : 0 ≤ normSq0S (I := I) g x r α :=
    normSq0S_nonneg (I := I) g x r α
  have hCnn : 0 ≤ ∏ j, g.inner x (v j) (v j) :=
    Finset.prod_nonneg (fun j _ => metric_inner_self_nonneg g x (v j))
  have hsqrt : Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r s x W) *
      Real.sqrt (normSq0S (I := I) g x r α) *
      ∏ j, Real.sqrt (g.inner x (v j) (v j)) =
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M) g r s x W *
        (normSq0S (I := I) g x r α * ∏ j, g.inner x (v j) (v j))) := by
    rw [Real.sqrt_mul hWnn, Real.sqrt_mul hAnn]
    rw [Real.sqrt_prod Finset.univ (fun j _ => metric_inner_self_nonneg g x (v j))]
    ring
  rw [hvalue]
  rw [← Real.sqrt_sq (abs_nonneg (∑ p, coef p * comp p)), sq_abs, hsqrt]
  exact Real.sqrt_le_sqrt hsq


end DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
