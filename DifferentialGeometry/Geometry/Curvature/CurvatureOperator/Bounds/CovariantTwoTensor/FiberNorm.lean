module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.Tensor02
public import DifferentialGeometry.Analysis.InnerProductSpace.BilinearOperatorNorm

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (dualTensorFrame exists_tangent_orthonormalBasis_with_norm_sum riemannianFiberNormSq_eq_sum_component_sq tensor_dualFrame_expansion)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqComponent_add fiberNormSqComponent_smul fiberNormSqComponent_sum fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq riemannianFiberNormSq_nonneg)

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor



open DifferentialGeometry.Geometry.TensorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
lemma sum_riemannianFiberNormSq_riemannOp_le_Cx
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace 0 2 I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 2 S n e K J)
    (T : TensorRSSpace 0 2 I x) :
    (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T)) ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j)
              (dualTensorFrame (I := I) (M := M) g x e a b))) *
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
  classical
  let K₀ : Fin 0 → Fin n := fun k => k.elim0
  let F : TensorRSSpace 0 2 I x → ℝ :=
    fun S => riemannianFiberNormSq (I := I) (M := M) g 0 2 x S
  let L : ((Fin 0 → Fin n) × (Fin 2 → Fin n)) → TensorRSSpace 0 2 I x →ₗ[ℝ] ℝ :=
    fun k =>
      { toFun := fun S => fiberNormSqComponent (I := I) (M := M) g x 0 2 S n e k.1 k.2
        map_add' := fun S S' =>
          fiberNormSqComponent_add (I := I) (M := M) g x 0 2 S S' n e k.1 k.2
        map_smul' := fun c S =>
          fiberNormSqComponent_smul (I := I) (M := M) g x 0 2 c S n e k.1 k.2 }
  let R : Fin n → Fin n → TensorRSSpace 0 2 I x →ₗ[ℝ] TensorRSSpace 0 2 I x :=
    fun i j => (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j)).toLinearMap
  let d : Fin n × Fin n → TensorRSSpace 0 2 I x :=
    fun p => dualTensorFrame (I := I) (M := M) g x e p.1 p.2
  let cT : Fin n × Fin n → ℝ :=
    fun p => fiberNormSqComponent (I := I) (M := M) g x 0 2 T n e K₀ (![p.1, p.2])
  have hF : ∀ S : TensorRSSpace 0 2 I x, F S = ∑ k, (L k S) ^ 2 := by
    intro S
    change riemannianFiberNormSq (I := I) (M := M) g 0 2 x S = _
    rw [hrepr S, ← Fintype.sum_prod_type'
      (f := fun (K : Fin 0 → Fin n) (J : Fin 2 → Fin n) =>
        fiberNormSqSummand (I := I) (M := M) g x 0 2 S n e K J)]
    exact Finset.sum_congr rfl (fun k _ => by
      simp only [L, fiberNormSqSummand_eq_component_sq]
      rfl)
  have hT : T = ∑ a : Fin n, ∑ b : Fin n, cT (a, b) • d (a, b) :=
    tensor_dualFrame_expansion (I := I) (M := M) g x e bse hbse horth T K₀
  have hParseval : (∑ a : Fin n, ∑ b : Fin n, cT (a, b) ^ 2) = F T :=
    (riemannianFiberNormSq_eq_sum_component_sq
      (I := I) (M := M) g x e hrepr T K₀).symm
  have h := Analysis.sum_sum_sq_apply_le_mul_sum_sum_sq_of_expand F L hF R hT hParseval
  change (∑ i : Fin n, ∑ j : Fin n, F (R i j T)) ≤
    (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, F (R i j (d (a, b)))) * F T
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_Cx_riemannianFiberNormSq_riemannOp_tensorCov_le
    (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ (v w : TangentSpace I x) (T : TensorRSSpace 0 2 I x),
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (riemannOp (tensorCov (I := I) g 0 2) x v w T) ≤
          Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
  classical
  obtain ⟨n, e, bse, _hn, hbse, horth, hpars, hexpand, hrepr⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  set R := riemannOp (tensorCov (I := I) g 0 2) x with hR_def
  set Cx : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
        (R (e i) (e j) (dualTensorFrame (I := I) (M := M) g x e a b)) with hCx_def
  have hCx_nonneg : 0 ≤ Cx := by
    rw [hCx_def]
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ => ?_))))
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 2 x _
  refine ⟨Cx, hCx_nonneg, ?_⟩
  intro v w T
  have hvv_nonneg : 0 ≤ g.inner x v v := by
    rw [← hpars v]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hww_nonneg : 0 ≤ g.inner x w w := by
    rw [← hpars w]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hvw : riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R v w T) ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T) := by
    rw [hR_def]
    exact riemannianFiberNormSq_riemannOp_tensorCov_le_mul_sum_of_frame
      (I := I) (M := M) g x e hpars hexpand hrepr v w T
  have hCxT : (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T)) ≤
      Cx * riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by
    rw [hCx_def]
    exact sum_riemannianFiberNormSq_riemannOp_le_Cx
      (I := I) (M := M) g x e bse hbse horth hrepr T
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R v w T)
        ≤ g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 2 x (R (e i) (e j) T) := hvw
    _ ≤ g.inner x v v * g.inner x w w *
            (Cx * riemannianFiberNormSq (I := I) (M := M) g 0 2 x T) := by
          refine mul_le_mul_of_nonneg_left hCxT ?_
          exact mul_nonneg hvv_nonneg hww_nonneg
    _ = Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x T := by ring



end DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor

end
