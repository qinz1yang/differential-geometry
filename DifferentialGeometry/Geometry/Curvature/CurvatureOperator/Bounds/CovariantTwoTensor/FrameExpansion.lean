import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Components
import DifferentialGeometry.Analysis.InnerProductSpace.BilinearOperatorNorm

open DifferentialGeometry.TensorMetric
  (fiberNormSqComponent
    fiberNormSqComponent_smul
    fiberNormSqComponent_sum
    fiberNormSqSummand
    fiberNormSqSummand_eq_component_sq
    riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
lemma exists_orthonormal_frame_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (b : M) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I b),
      n = Module.finrank ℝ (TangentSpace I b) ∧
      (∀ i j : Fin n, g.inner b (e i) (e j) = if i = j then (1 : ℝ) else 0) ∧
      (∀ v : TangentSpace I b, ∑ i : Fin n, g.inner b (e i) v ^ 2 = g.inner b v v) ∧
      ∀ S : TensorRSSpace r s I b,
        riemannianFiberNormSq (I := I) (M := M) g r s b S =
          ∑ K : Fin r → Fin n, ∑ J : Fin s → Fin n,
            fiberNormSqSummand (I := I) (M := M) g b r s S n e K J := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I b) := g.toRiemannianMetric.toCore b
  have hc : ContinuousAt (fun v : TangentSpace I b => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt b
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I b |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded b
  let nag : NormedAddCommGroup (TangentSpace I b) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I b) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank ℝ (TangentSpace I b) with hn_def
  set e : OrthonormalBasis (Fin n) ℝ (TangentSpace I b) := stdOrthonormalBasis ℝ _ with he_def
  have hinner_eq : ∀ u v : TangentSpace I b, (inner ℝ u v : ℝ) = g.inner b u v :=
    fun u v => rfl
  refine ⟨n, fun i => e i, rfl, ?_, ?_, ?_⟩
  · intro i j
    have horth : Orthonormal ℝ (fun i : Fin n => e i) := e.orthonormal
    have hite := (orthonormal_iff_ite (𝕜 := ℝ) (E := TangentSpace I b)).mp horth i j
    rw [← hinner_eq (e i) (e j)]
    exact hite
  · intro v
    have hpars : ∑ i : Fin n, (inner ℝ (e i) v : ℝ) ^ 2 = ‖v‖ ^ 2 :=
      OrthonormalBasis.sum_sq_inner_right e v
    have hnorm_sq : (‖v‖ : ℝ) ^ 2 = g.inner b v v := by
      have hri : (inner ℝ v v : ℝ) = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      rw [hinner_eq v v] at hri
      exact hri.symm
    calc
      ∑ i : Fin n, g.inner b (e i) v ^ 2
          = ∑ i : Fin n, (inner ℝ (e i) v : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [hinner_eq (e i) v]
      _ = ‖v‖ ^ 2 := hpars
      _ = g.inner b v v := hnorm_sq
  · intro S
    rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [T2Space M]
    [BoundarylessManifold I M] in
lemma tangent_frame_expansion
    (g : SmoothRiemannianMetric I M) (b : M) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I b),
      n = Module.finrank ℝ (TangentSpace I b) ∧
      (∀ i j : Fin n, g.inner b (e i) (e j) = if i = j then (1 : ℝ) else 0) ∧
      (∀ v : TangentSpace I b, ∑ i : Fin n, g.inner b (e i) v ^ 2 = g.inner b v v) ∧
      (∀ v : TangentSpace I b, v = ∑ i : Fin n, g.inner b (e i) v • e i) ∧
      ∀ S : TensorRSSpace 0 2 I b,
        riemannianFiberNormSq (I := I) (M := M) g 0 2 b S =
          ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
            fiberNormSqSummand (I := I) (M := M) g b 0 2 S n e K J := by
  classical
  let cd : InnerProductSpace.Core ℝ (TangentSpace I b) := g.toRiemannianMetric.toCore b
  have hc : ContinuousAt (fun v : TangentSpace I b => cd.inner v v) 0 :=
    g.toRiemannianMetric.continuousAt b
  have hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I b |
      RCLike.re (cd.inner v v) < 1} :=
    g.toRiemannianMetric.isVonNBounded b
  let nag : NormedAddCommGroup (TangentSpace I b) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  let ips : InnerProductSpace ℝ (TangentSpace I b) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  set n : ℕ := Module.finrank ℝ (TangentSpace I b) with hn_def
  set e : OrthonormalBasis (Fin n) ℝ (TangentSpace I b) := stdOrthonormalBasis ℝ _ with he_def
  have hinner_eq : ∀ u v : TangentSpace I b, (inner ℝ u v : ℝ) = g.inner b u v :=
    fun u v => rfl
  refine ⟨n, fun i => e i, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j
    have horth : Orthonormal ℝ (fun i : Fin n => e i) := e.orthonormal
    have hite := (orthonormal_iff_ite (𝕜 := ℝ) (E := TangentSpace I b)).mp horth i j
    rw [← hinner_eq (e i) (e j)]
    exact hite
  · intro v
    have hpars : ∑ i : Fin n, (inner ℝ (e i) v : ℝ) ^ 2 = ‖v‖ ^ 2 :=
      OrthonormalBasis.sum_sq_inner_right e v
    have hnorm_sq : (‖v‖ : ℝ) ^ 2 = g.inner b v v := by
      have hri : (inner ℝ v v : ℝ) = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      rw [hinner_eq v v] at hri
      exact hri.symm
    calc
      ∑ i : Fin n, g.inner b (e i) v ^ 2
          = ∑ i : Fin n, (inner ℝ (e i) v : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_); rw [hinner_eq (e i) v]
      _ = ‖v‖ ^ 2 := hpars
      _ = g.inner b v v := hnorm_sq
  · intro v
    have hrepr : ∑ i : Fin n, (inner ℝ (e i) v : ℝ) • e i = v :=
      OrthonormalBasis.sum_repr' e v
    have hcongr : (∑ i : Fin n, g.inner b (e i) v • e i) =
        ∑ i : Fin n, (inner ℝ (e i) v : ℝ) • e i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hinner_eq (e i) v]
    rw [hcongr, hrepr]
  · intro S
    rfl

private lemma clm_apply_smul_sum
    {α : Type*} [AddCommMonoid α] [Module ℝ α] [TopologicalSpace α]
    {β : Type*} [AddCommMonoid β] [Module ℝ β] [TopologicalSpace β]
    {ι : Type*} (R : α →L[ℝ] β) (s : Finset ι) (c : ι → ℝ) (f : ι → α) :
    R (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • R (f i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => map_smul R (c i) (f i))

omit [NeZero (Module.finrank ℝ E)] in
lemma riemannOp_tensorCov_frame_expand
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hv_expand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 2 I x) :
    riemannOp (tensorCov (I := I) g 0 2) x v w T =
      ∑ i : Fin n, ∑ j : Fin n,
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T := by
  classical
  set R := riemannOp (tensorCov (I := I) g 0 2) x with hR_def
  have hv : v = ∑ i : Fin n, g.inner x (e i) v • e i := hv_expand v
  have hw : w = ∑ j : Fin n, g.inner x (e j) w • e j := hv_expand w
  have hRv : R v = ∑ i : Fin n, g.inner x (e i) v • R (e i) := by
    conv_lhs => rw [hv]
    exact clm_apply_smul_sum R Finset.univ (fun i => g.inner x (e i) v) e
  have hRvw : R v w = ∑ i : Fin n, g.inner x (e i) v • R (e i) w := by
    rw [hRv, sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_apply]
  have hRei_w : ∀ i : Fin n, R (e i) w =
      ∑ j : Fin n, g.inner x (e j) w • R (e i) (e j) := by
    intro i
    conv_lhs => rw [hw]
    exact clm_apply_smul_sum (R (e i)) Finset.univ (fun j => g.inner x (e j) w) e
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
lemma fiberNormSqSummand_riemannOp_tensorCov_vw_le
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 2 I x)
    (K : Fin 0 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqSummand (I := I) (M := M) g x 0 2
        (riemannOp (tensorCov (I := I) g 0 2) x v w T) n e K J ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 2
            (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J := by
  have hexp := riemannOp_tensorCov_frame_expand (I := I) (M := M) g x e hexpand v w T
  set c : Fin n × Fin n → ℝ := fun p => g.inner x (e p.1) v * g.inner x (e p.2) w
  set a : Fin n × Fin n → ℝ := fun p =>
    fiberNormSqComponent (I := I) (M := M) g x 0 2
      (riemannOp (tensorCov (I := I) g 0 2) x (e p.1) (e p.2) T) n e K J
  have hcomp :
      fiberNormSqComponent (I := I) (M := M) g x 0 2
          (riemannOp (tensorCov (I := I) g 0 2) x v w T) n e K J =
        ∑ p : Fin n × Fin n, c p * a p := by
    rw [hexp]
    rw [show (∑ i : Fin n, ∑ j : Fin n,
          (g.inner x (e i) v * g.inner x (e j) w) •
            riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) =
        ∑ p : Fin n × Fin n,
          (g.inner x (e p.1) v * g.inner x (e p.2) w) •
            riemannOp (tensorCov (I := I) g 0 2) x (e p.1) (e p.2) T from
      (Fintype.sum_prod_type' (f := fun i j =>
        (g.inner x (e i) v * g.inner x (e j) w) •
          riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T)).symm]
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
        fiberNormSqSummand (I := I) (M := M) g x 0 2
          (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J := by
    simp only [a, fiberNormSqSummand_eq_component_sq]
    rw [Fintype.sum_prod_type]
  rw [fiberNormSqSummand_eq_component_sq, hcomp, ← ha]
  rw [hc] at hCS
  exact hCS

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
lemma riemannianFiberNormSq_riemannOp_tensorCov_le_mul_sum_of_frame
    (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ u : TangentSpace I x, ∑ i : Fin n, g.inner x (e i) u ^ 2 = g.inner x u u)
    (hexpand : ∀ u : TangentSpace I x, u = ∑ i : Fin n, g.inner x (e i) u • e i)
    (hrepr : ∀ S : TensorRSSpace 0 2 I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x S =
        ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
          fiberNormSqSummand (I := I) (M := M) g x 0 2 S n e K J)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 2 I x) :
    riemannianFiberNormSq (I := I) (M := M) g 0 2 x
        (riemannOp (tensorCov (I := I) g 0 2) x v w T) ≤
      g.inner x v v * g.inner x w w *
        ∑ i : Fin n, ∑ j : Fin n,
          riemannianFiberNormSq (I := I) (M := M) g 0 2 x
            (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) := by
  rw [hrepr (riemannOp (tensorCov (I := I) g 0 2) x v w T)]
  have hterm : ∀ K : Fin 0 → Fin n, ∀ J : Fin 2 → Fin n,
      fiberNormSqSummand (I := I) (M := M) g x 0 2
          (riemannOp (tensorCov (I := I) g 0 2) x v w T) n e K J ≤
        g.inner x v v * g.inner x w w *
          ∑ i : Fin n, ∑ j : Fin n,
            fiberNormSqSummand (I := I) (M := M) g x 0 2
              (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J :=
    fun K J => fiberNormSqSummand_riemannOp_tensorCov_vw_le
      (I := I) (M := M) g x e hpars hexpand v w T K J
  calc
    (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
        fiberNormSqSummand (I := I) (M := M) g x 0 2
          (riemannOp (tensorCov (I := I) g 0 2) x v w T) n e K J)
        ≤ ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
            g.inner x v v * g.inner x w w *
              ∑ i : Fin n, ∑ j : Fin n,
                fiberNormSqSummand (I := I) (M := M) g x 0 2
                  (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J := by
          exact Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => hterm K J))
    _ = g.inner x v v * g.inner x w w *
          ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
            ∑ i : Fin n, ∑ j : Fin n,
              fiberNormSqSummand (I := I) (M := M) g x 0 2
                (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun K _ => by rw [Finset.mul_sum])
    _ = g.inner x v v * g.inner x w w *
          ∑ i : Fin n, ∑ j : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x
              (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) := by
          congr 1
          rw [show (∑ i : Fin n, ∑ j : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g 0 2 x
                  (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T)) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                fiberNormSqSummand (I := I) (M := M) g x 0 2
                  (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J from by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            exact hrepr (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T)]
          rw [show (∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                ∑ i : Fin n, ∑ j : Fin n,
                  fiberNormSqSummand (I := I) (M := M) g x 0 2
                    (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J) =
              ∑ i : Fin n, ∑ j : Fin n, ∑ K : Fin 0 → Fin n, ∑ J : Fin 2 → Fin n,
                fiberNormSqSummand (I := I) (M := M) g x 0 2
                  (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J from by
            exact sum_sum_sum_sum_comm (fun (K : Fin 0 → Fin n) (J : Fin 2 → Fin n)
              (i : Fin n) (j : Fin n) =>
              fiberNormSqSummand (I := I) (M := M) g x 0 2
                (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) n e K J)]


omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_riemannOp_tensorCov_vw_factor_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (T : TensorRSSpace 0 2 I x) :
    ∃ (n : ℕ) (e : Fin n → TangentSpace I x),
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (riemannOp (tensorCov (I := I) g 0 2) x v w T) ≤
        g.inner x v v * g.inner x w w *
          ∑ i : Fin n, ∑ j : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 2 x
              (riemannOp (tensorCov (I := I) g 0 2) x (e i) (e j) T) := by
  obtain ⟨n, e, _hn, _horth, hpars, hexpand, hrepr⟩ :=
    tangent_frame_expansion (I := I) (M := M) g x
  exact ⟨n, e,
    riemannianFiberNormSq_riemannOp_tensorCov_le_mul_sum_of_frame
      (I := I) (M := M) g x e hpars hexpand hrepr v w T⟩

end Elliptic
end Analysis
end DifferentialGeometry

end
