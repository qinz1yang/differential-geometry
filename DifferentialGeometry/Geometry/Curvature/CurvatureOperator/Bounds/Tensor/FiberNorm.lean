import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
import DifferentialGeometry.Analysis.InnerProductSpace.BilinearOperatorNorm

open DifferentialGeometry.TensorMetric
  (dualTensorFrameRS
    dualTensorFrameS
    exists_tangent_orthonormalBasisRS_with_norm_sum
    fiberNormSqComponent
    fiberNormSqComponent_add
    fiberNormSqComponent_smul
    fiberNormSqComponent_sum
    fiberNormSqSummand
    fiberNormSqSummand_eq_component_sq
    riemannianFiberNormSq
    riemannianFiberNormSq_eq_sum_componentRS_sq
    riemannianFiberNormSq_eq_sum_componentS_sq
    riemannianFiberNormSq_nonneg
    tensorRS_dualFrame_expansion
    tensorS_dualFrame_expansion)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private local instance clm1_ts (r s : ℕ) (x : M) :
    TopologicalSpace (Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.topologicalSpace
private local instance clm1_ca (r s : ℕ) (x : M) :
    ContinuousAdd (Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
private local instance clm1_acm (r s : ℕ) (x : M) :
    AddCommMonoid (Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.addCommMonoid
private local instance clm1_mod (r s : ℕ) (x : M) :
    Module ℝ (Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.module
private local instance clm2_ts (r s : ℕ) (x : M) :
    TopologicalSpace (TangentSpace I x →L[ℝ] Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.topologicalSpace
private local instance clm2_ca (r s : ℕ) (x : M) :
    ContinuousAdd (TangentSpace I x →L[ℝ] Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.isTopologicalAddGroup.toContinuousAdd
private local instance clm2_acm (r s : ℕ) (x : M) :
    AddCommMonoid (TangentSpace I x →L[ℝ] Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.addCommMonoid
private local instance clm2_mod (r s : ℕ) (x : M) :
    Module ℝ (TangentSpace I x →L[ℝ] Tensor0SBundle.TensorRSSpace r s I x →L[ℝ]
      Tensor0SBundle.TensorRSSpace r s I x) :=
  ContinuousLinearMap.module

private lemma clmFinsetSum {X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    {ι : Type*} (f : X →L[ℝ] Y) (t : Finset ι) (u : ι → X) :
    f (∑ i ∈ t, u i) = ∑ i ∈ t, f (u i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ContinuousLinearMap.map_zero]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ContinuousLinearMap.map_add, ih]


private lemma sum_sum_sum_sum_comm
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have hL : (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ q : α × β, ∑ p : γ × δ, F q.1 q.2 p.1 p.2 := by
    rw [← Fintype.sum_prod_type' (f := fun (a : α) (b : β) => ∑ c, ∑ d, F a b c d)]
    exact Finset.sum_congr rfl (fun q _ =>
      (Fintype.sum_prod_type' (f := fun c d => F q.1 q.2 c d)).symm)
  have hR : (∑ c, ∑ d, ∑ a, ∑ b, F a b c d) =
      ∑ p : γ × δ, ∑ q : α × β, F q.1 q.2 p.1 p.2 := by
    rw [← Fintype.sum_prod_type' (f := fun (c : γ) (d : δ) => ∑ a, ∑ b, F a b c d)]
    exact Finset.sum_congr rfl (fun p _ =>
      (Fintype.sum_prod_type' (f := fun a b => F a b p.1 p.2)).symm)
  rw [hL, hR, Finset.sum_comm]

omit [NeZero (Module.finrank ℝ E)] in
lemma riemannOp_tensorCov_frame_expand_rs
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hv_expand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x) :
    riemannOp (tensorCov (I := I) g r s) x v w T =
      ∑ i : Fin n, ∑ j : Fin n,
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T := by
  classical
  set R := riemannOp (tensorCov (I := I) g r s) x with hR_def
  have hv : v = ∑ i : Fin n, g.inner x (e i) v • e i := hv_expand v
  have hw : w = ∑ j : Fin n, g.inner x (e j) w • e j := hv_expand w
  have hRv : R v = ∑ i : Fin n, g.inner x (e i) v • R (e i) := by
    conv_lhs => rw [hv]
    rw [clmFinsetSum R]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ContinuousLinearMap.map_smul]
  have hRvw : R v w = ∑ i : Fin n, g.inner x (e i) v • R (e i) w := by
    rw [hRv, sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_apply]
  have hRei_w : ∀ i : Fin n, R (e i) w =
      ∑ j : Fin n, g.inner x (e j) w • R (e i) (e j) := by
    intro i
    conv_lhs => rw [hw]
    rw [clmFinsetSum (R (e i))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ContinuousLinearMap.map_smul]
  have hRvwT : R v w T = ∑ i : Fin n, g.inner x (e i) v • (R (e i) w) T := by
    rw [hRvw, sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_apply]
  rw [hRvwT]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hRei_w i]
  rw [sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [smul_apply, smul_smul]

omit [NeZero (Module.finrank ℝ E)] in
lemma riemannOp_tensorCovS_frame_expand
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hv_expand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 s I x) :
    riemannOp (tensorCov (I := I) g 0 s) x v w T =
      ∑ i : Fin n, ∑ j : Fin n,
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g 0 s) x (e i) (e j) T :=
  riemannOp_tensorCov_frame_expand_rs (I := I) (M := M) g x 0 s e hv_expand v w T

omit [NeZero (Module.finrank ℝ E)] in
lemma fiberNormSqSummand_riemannOp_tensorCov_vw_le_rs
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g x r s
        (riemannOp (tensorCov (I := I) g r s) x v w T) n e K J ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J := by
  have hexp := riemannOp_tensorCov_frame_expand_rs (I := I) (M := M) g x r s e hexpand v w T
  set c : Fin n × Fin n → ℝ := fun p => g.inner x (e p.1) v * g.inner x (e p.2) w
  set a : Fin n × Fin n → ℝ := fun p =>
    fiberNormSqComponent (I := I) (M := M) g x r s
      (riemannOp (tensorCov (I := I) g r s) x (e p.1) (e p.2) T) n e K J
  have hcomp :
      fiberNormSqComponent (I := I) (M := M) g x r s
          (riemannOp (tensorCov (I := I) g r s) x v w T) n e K J =
        ∑ p : Fin n × Fin n, c p * a p := by
    rw [hexp]
    rw [show (∑ i : Fin n, ∑ j : Fin n,
          (g.inner x (e i) v * g.inner x (e j) w) •
            riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) =
        ∑ p : Fin n × Fin n,
          (g.inner x (e p.1) v * g.inner x (e p.2) w) •
            riemannOp (tensorCov (I := I) g r s) x (e p.1) (e p.2) T from
      (Fintype.sum_prod_type' (f := fun i j =>
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T)).symm]
    rw [fiberNormSqComponent_sum]
    exact Finset.sum_congr rfl (fun p _ => by
      rw [fiberNormSqComponent_smul])
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c a
  have hc : (∑ p : Fin n × Fin n, c p ^ 2) = g.inner x v v * g.inner x w w := by
    simp only [c]
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow]
    rw [← Finset.sum_mul_sum, hpars v, hpars w]
  have ha : (∑ p : Fin n × Fin n, a p ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        fiberNormSqSummand (I := I) (M := M) g x r s
          (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J := by
    simp only [a, fiberNormSqSummand_eq_component_sq]
    rw [Fintype.sum_prod_type]
  rw [fiberNormSqSummand_eq_component_sq, hcomp, ← ha]
  rw [hc] at hCS
  exact hCS

omit [NeZero (Module.finrank ℝ E)] in
lemma fiberNormSqSummand_riemannOp_tensorCovS_vw_le
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 s I x)
    (K : Fin 0 → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g x 0 s
        (riemannOp (tensorCov (I := I) g 0 s) x v w T) n e K J ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s
            (riemannOp (tensorCov (I := I) g 0 s) x (e i) (e j) T) n e K J :=
  fiberNormSqSummand_riemannOp_tensorCov_vw_le_rs
    (I := I) (M := M) g x 0 s e hpars hexpand v w T K J

omit [NeZero (Module.finrank ℝ E)] in
lemma riemannianFiberNormSq_riemannOp_tensorCov_le_mul_sum_of_frame_rs
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq (I := I) (M := M) g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s S n e K J)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x) :
    riemannianFiberNormSq (I := I) (M := M) g r s x
        (riemannOp (tensorCov (I := I) g r s) x v w T) ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g r s x
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) := by
  rw [hrepr (riemannOp (tensorCov (I := I) g r s) x v w T)]
  have hterm : ∀ K : Fin r → Fin n, ∀ J : Fin s → Fin n,
      fiberNormSqSummand (I := I) (M := M) g x r s
          (riemannOp (tensorCov (I := I) g r s) x v w T) n e K J ≤
        g.inner x v v * g.inner x w w *
          ∑ i : Fin n, ∑ j : Fin n,
            fiberNormSqSummand (I := I) (M := M) g x r s
              (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J :=
    fun K J => fiberNormSqSummand_riemannOp_tensorCov_vw_le_rs
      (I := I) (M := M) g x r s e hpars hexpand v w T K J
  calc
    (∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
        fiberNormSqSummand (I := I) (M := M) g x r s
          (riemannOp (tensorCov (I := I) g r s) x v w T) n e K J)
        ≤ ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
            g.inner x v v * g.inner x w w *
              ∑ i : Fin n, ∑ j : Fin n,
                fiberNormSqSummand (I := I) (M := M) g x r s
                  (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J := by
          exact Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => hterm K J))
    _ = g.inner x v v * g.inner x w w *
          ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              fiberNormSqSummand (I := I) (M := M) g x r s
                (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J := by
          simp only [Finset.mul_sum]
    _ = g.inner x v v * g.inner x w w *
          ∑ i : Fin n, ∑ j : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g r s x
              (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) := by
          congr 1
          rw [show (∑ i : Fin n, ∑ j : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g r s x
                  (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T)) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
                fiberNormSqSummand (I := I) (M := M) g x r s
                  (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J from by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            exact hrepr (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T)]
          exact sum_sum_sum_sum_comm (fun (K : Fin r → Fin n) (J : Fin s → Fin n)
            (i : Fin n) (j : Fin n) =>
            fiberNormSqSummand (I := I) (M := M) g x r s
              (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J)

omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_riemannOp_tensorCovS_vw_factor_le
    (g : SmoothRiemannianMetric I M) (t : ℕ) (x : M)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 t I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      (∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) ∧
      (∀ S : TensorRSSpace 0 t I x,
        riemannianFiberNormSq (I := I) (M := M) g 0 t x S =
          ∑ K : Fin 0 → Fin n, ∑ J : Fin t → Fin n,
            fiberNormSqSummand (I := I) (M := M) g x 0 t S n e K J) ∧
      riemannianFiberNormSq (I := I) (M := M) g 0 t x
          (riemannOp (tensorCov (I := I) g 0 t) x v w T) ≤
        g.inner x v v * g.inner x w w *
          ∑ i : Fin n, ∑ j : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 t x
              (riemannOp (tensorCov (I := I) g 0 t) x (e i) (e j) T) := by
  obtain ⟨n, e, _bse, _hn, _hbse, horth, hpars, hexpand, hrepr⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g 0 t x
  exact ⟨n, e, horth, hrepr,
    riemannianFiberNormSq_riemannOp_tensorCov_le_mul_sum_of_frame_rs
      (I := I) (M := M) g x 0 t e hpars hexpand hrepr v w T⟩

omit [NeZero (Module.finrank ℝ E)] in
lemma riemannOp_tensorCovRS_frame_expand
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hv_expand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x) :
    riemannOp (tensorCov (I := I) g r s) x v w T =
      ∑ i : Fin n, ∑ j : Fin n,
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T :=
  riemannOp_tensorCov_frame_expand_rs (I := I) (M := M) g x r s e hv_expand v w T

omit [NeZero (Module.finrank ℝ E)] in
lemma fiberNormSqSummand_riemannOp_tensorCovRS_vw_le
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace r s I x)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g x r s
        (riemannOp (tensorCov (I := I) g r s) x v w T) n e K J ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T) n e K J :=
  fiberNormSqSummand_riemannOp_tensorCov_vw_le_rs
    (I := I) (M := M) g x r s e hpars hexpand v w T K J

omit [NeZero (Module.finrank ℝ E)] in
lemma sum_riemannianFiberNormSq_riemannOpS_le_Cx
    (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace 0 s I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J)
    (T : TensorRSSpace 0 s I x) :
    (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (riemannOp (tensorCov (I := I) g 0 s) x (e i) (e j) T)) ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin s → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (riemannOp (tensorCov (I := I) g 0 s) x (e i) (e j)
              (dualTensorFrameS (I := I) (M := M) g x s e J))) *
        riemannianFiberNormSq (I := I) (M := M) g 0 s x T := by
  classical
  let K₀ : Fin 0 → Fin n := fun k => k.elim0
  let F : TensorRSSpace 0 s I x → ℝ :=
    fun S => riemannianFiberNormSq (I := I) (M := M) g 0 s x S
  let L : ((Fin 0 → Fin n) × (Fin s → Fin n)) → TensorRSSpace 0 s I x →ₗ[ℝ] ℝ :=
    fun k =>
      { toFun := fun S => fiberNormSqComponent (I := I) (M := M) g x 0 s S n e k.1 k.2
        map_add' := fun S S' =>
          fiberNormSqComponent_add (I := I) (M := M) g x 0 s S S' n e k.1 k.2
        map_smul' := fun c S =>
          fiberNormSqComponent_smul (I := I) (M := M) g x 0 s c S n e k.1 k.2 }
  let R : Fin n → Fin n → TensorRSSpace 0 s I x →ₗ[ℝ] TensorRSSpace 0 s I x :=
    fun i j => (riemannOp (tensorCov (I := I) g 0 s) x (e i) (e j)).toLinearMap
  let d : (Fin s → Fin n) → TensorRSSpace 0 s I x :=
    fun J => dualTensorFrameS (I := I) (M := M) g x s e J
  let cT : (Fin s → Fin n) → ℝ :=
    fun J => fiberNormSqComponent (I := I) (M := M) g x 0 s T n e K₀ J
  have hF : ∀ S : TensorRSSpace 0 s I x, F S = ∑ k, (L k S) ^ 2 := by
    intro S
    change riemannianFiberNormSq (I := I) (M := M) g 0 s x S = _
    rw [hrepr S, ← Fintype.sum_prod_type'
      (f := fun (K : Fin 0 → Fin n) (J : Fin s → Fin n) =>
        fiberNormSqSummand (I := I) (M := M) g x 0 s S n e K J)]
    exact Finset.sum_congr rfl (fun k _ => by
      simp only [L, fiberNormSqSummand_eq_component_sq]
      rfl)
  have hT : T = ∑ J : Fin s → Fin n, cT J • d J :=
    tensorS_dualFrame_expansion (I := I) (M := M) g x s e bse hbse horth T K₀
  have hParseval : (∑ J : Fin s → Fin n, cT J ^ 2) = F T :=
    (riemannianFiberNormSq_eq_sum_componentS_sq
      (I := I) (M := M) g x s e hrepr T K₀).symm
  have h := sum_sum_sq_apply_le_mul_sum_sq_of_expand F L hF R hT hParseval
  change (∑ i : Fin n, ∑ j : Fin n, F (R i j T)) ≤
    (∑ i : Fin n, ∑ j : Fin n, ∑ J : Fin s → Fin n, F (R i j (d J))) * F T
  exact h

omit [NeZero (Module.finrank ℝ E)] in
lemma sum_riemannianFiberNormSq_riemannOpRS_le_Cx
    (g : SmoothRiemannianMetric I M) (x : M) (r s : ℕ)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hbse : ∀ i : Fin n, bse i = e i)
    (horth : ∀ i j : Fin n, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hrepr : ∀ S : TensorRSSpace r s I x,
      riemannianFiberNormSq (I := I) (M := M) g r s x S =
        ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x r s S n e K J)
    (T : TensorRSSpace r s I x) :
    (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g r s x
          (riemannOp (tensorCov (I := I) g r s) x (e i) (e j) T)) ≤
      (∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
          riemannianFiberNormSq (I := I) (M := M) g r s x
            (riemannOp (tensorCov (I := I) g r s) x (e i) (e j)
              (dualTensorFrameRS (I := I) (M := M) g x r s e K J))) *
        riemannianFiberNormSq (I := I) (M := M) g r s x T := by
  classical
  let F : TensorRSSpace r s I x → ℝ :=
    fun S => riemannianFiberNormSq (I := I) (M := M) g r s x S
  let L : ((Fin r → Fin n) × (Fin s → Fin n)) → TensorRSSpace r s I x →ₗ[ℝ] ℝ :=
    fun k =>
      { toFun := fun S => fiberNormSqComponent (I := I) (M := M) g x r s S n e k.1 k.2
        map_add' := fun S S' =>
          fiberNormSqComponent_add (I := I) (M := M) g x r s S S' n e k.1 k.2
        map_smul' := fun c S =>
          fiberNormSqComponent_smul (I := I) (M := M) g x r s c S n e k.1 k.2 }
  let R : Fin n → Fin n → TensorRSSpace r s I x →ₗ[ℝ] TensorRSSpace r s I x :=
    fun i j => (riemannOp (tensorCov (I := I) g r s) x (e i) (e j)).toLinearMap
  let d : (Fin r → Fin n) → (Fin s → Fin n) → TensorRSSpace r s I x :=
    fun K J => dualTensorFrameRS (I := I) (M := M) g x r s e K J
  let cT : (Fin r → Fin n) → (Fin s → Fin n) → ℝ :=
    fun K J => fiberNormSqComponent (I := I) (M := M) g x r s T n e K J
  have hF : ∀ S : TensorRSSpace r s I x, F S = ∑ k, (L k S) ^ 2 := by
    intro S
    change riemannianFiberNormSq (I := I) (M := M) g r s x S = _
    rw [hrepr S, ← Fintype.sum_prod_type'
      (f := fun (K : Fin r → Fin n) (J : Fin s → Fin n) =>
        fiberNormSqSummand (I := I) (M := M) g x r s S n e K J)]
    exact Finset.sum_congr rfl (fun k _ => by
      simp only [L, fiberNormSqSummand_eq_component_sq]
      rfl)
  have hT : T = ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n, cT K J • d K J :=
    tensorRS_dualFrame_expansion (I := I) (M := M) g x r s e bse hbse horth T
  have hParseval : (∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n, cT K J ^ 2) = F T :=
    (riemannianFiberNormSq_eq_sum_componentRS_sq
      (I := I) (M := M) g x r s e hrepr T).symm
  have h := sum_sum_sq_apply_le_mul_sum_sum_sq_of_expand F L hF R hT hParseval
  change (∑ i : Fin n, ∑ j : Fin n, F (R i j T)) ≤
    (∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
      F (R i j (d K J))) * F T
  exact h

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_Cx_riemannianFiberNormSq_riemannOp_tensorCovS_le_rs
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ (v w : TangentSpace I x) (T : TensorRSSpace r s I x),
        riemannianFiberNormSq (I := I) (M := M) g r s x
            (riemannOp (tensorCov (I := I) g r s) x v w T) ≤
          Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g r s x T := by
  classical
  obtain ⟨n, e, bse, _hn, hbse, horth, hpars, hexpand, hrepr⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g r s x
  set R := riemannOp (tensorCov (I := I) g r s) x with hR_def
  set Cx : ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
      riemannianFiberNormSq (I := I) (M := M) g r s x
        (R (e i) (e j) (dualTensorFrameRS (I := I) (M := M) g x r s e K J)) with hCx_def
  have hCx_nonneg : 0 ≤ Cx := by
    rw [hCx_def]
    refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun K _ => Finset.sum_nonneg (fun J _ => ?_))))
    exact riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _
  refine ⟨Cx, hCx_nonneg, ?_⟩
  intro v w T
  have hvv_nonneg : 0 ≤ g.inner x v v := by
    rw [← hpars v]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hww_nonneg : 0 ≤ g.inner x w w := by
    rw [← hpars w]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hvw : riemannianFiberNormSq (I := I) (M := M) g r s x (R v w T) ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g r s x (R (e i) (e j) T) := by
    rw [hR_def]
    exact riemannianFiberNormSq_riemannOp_tensorCov_le_mul_sum_of_frame_rs
      (I := I) (M := M) g x r s e hpars hexpand hrepr v w T
  have hCxT : (∑ i : Fin n, ∑ j : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g r s x (R (e i) (e j) T)) ≤
      Cx * riemannianFiberNormSq (I := I) (M := M) g r s x T := by
    rw [hCx_def]
    exact sum_riemannianFiberNormSq_riemannOpRS_le_Cx
      (I := I) (M := M) g x r s e bse hbse horth hrepr T
  calc
    riemannianFiberNormSq (I := I) (M := M) g r s x (R v w T)
        ≤ g.inner x v v * g.inner x w w *
            ∑ i : Fin n, ∑ j : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g r s x (R (e i) (e j) T) := hvw
    _ ≤ g.inner x v v * g.inner x w w *
            (Cx * riemannianFiberNormSq (I := I) (M := M) g r s x T) := by
          refine mul_le_mul_of_nonneg_left hCxT ?_
          exact mul_nonneg hvv_nonneg hww_nonneg
    _ = Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g r s x T := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_Cx_riemannianFiberNormSq_riemannOp_tensorCovS_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) :
    ∃ Cx : ℝ, 0 ≤ Cx ∧
      ∀ (v w : TangentSpace I x) (T : TensorRSSpace 0 s I x),
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
            (riemannOp (tensorCov (I := I) g 0 s) x v w T) ≤
          Cx * g.inner x v v * g.inner x w w *
            riemannianFiberNormSq (I := I) (M := M) g 0 s x T :=
  exists_Cx_riemannianFiberNormSq_riemannOp_tensorCovS_le_rs
    (I := I) (M := M) g 0 s x

end Elliptic
end Analysis
end DifferentialGeometry

end
