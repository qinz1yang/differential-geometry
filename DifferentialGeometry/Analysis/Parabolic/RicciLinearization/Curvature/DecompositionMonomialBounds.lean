module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Geometry.Operator.Curvature.MonomialContraction
public import DifferentialGeometry.Geometry.Operator.Tensor.FrameComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq)

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Curvature




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private lemma sum_fun_fin_four_eval_zero_one {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ K : Fin 4 → Fin n, F (K 0) (K 1) =
      ((n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, F k l := by
  classical
  have h1 : ∑ p : Fin n × (Fin 3 → Fin n), F p.1 (p.2 0) =
      ∑ K : Fin 4 → Fin n, F (K 0) (K 1) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 4 => Fin n))
      (fun p => F p.1 (p.2 0)) (fun K => F (K 0) (K 1)) (fun p => rfl)
  rw [← h1, Fintype.sum_prod_type]
  have h2 : ∀ k : Fin n, ∑ f : Fin 3 → Fin n, F k (f 0) =
      ((n : ℝ) ^ 2) * ∑ l : Fin n, F k l := by
    intro k
    have h3 : ∑ q : Fin n × (Fin 2 → Fin n), F k q.1 =
        ∑ f : Fin 3 → Fin n, F k (f 0) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => Fin n))
        (fun q => F k q.1) (fun f => F k (f 0)) (fun q => rfl)
    rw [← h3, Fintype.sum_prod_type]
    have h4 : ∀ l : Fin n, ∑ _r : Fin 2 → Fin n, F k l = ((n : ℝ) ^ 2) * F k l := by
      intro l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun l _ => h4 l), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => h2 k), ← Finset.mul_sum]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_right_sum (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) {d : ℕ} (c : Fin d → ℝ) (v : Fin d → TangentSpace I x) :
    g.inner x u (∑ b, c b • v b) = ∑ b, c b * g.inner x u (v b) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun b _ => by rw [map_smul, smul_eq_mul])

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_left_sum (g : SmoothRiemannianMetric I M) (x : M)
    {d : ℕ} (c : Fin d → ℝ) (v : Fin d → TangentSpace I x) (u : TangentSpace I x) :
    g.inner x (∑ a, c a • v a) u = ∑ a, c a * g.inner x (v a) u := by
  have h1 : g.inner x (∑ a, c a • v a) = ∑ a, c a • g.inner x (v a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [map_smul])
  rw [h1, sum_apply]
  exact Finset.sum_congr rfl (fun a _ => by
    rw [smul_apply, smul_eq_mul])

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_orthonormal_pair (g₁ : SmoothRiemannianMetric I M) (x : M)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (c c' : Fin d → ℝ) :
    g₁.inner x (∑ a, c a • B a) (∑ b, c' b • B b) = ∑ a, c a * c' a := by
  rw [metric_inner_left_sum (I := I) (M := M) g₁ x c B]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [metric_inner_right_sum (I := I) (M := M) g₁ x (B a) c' B]
  congr 1
  rw [Finset.sum_congr rfl (fun b _ => by rw [hB a b, mul_ite, mul_one, mul_zero])]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ a)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma sum_sq_component_le_of_orthonormal
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (h1mδ : (0 : ℝ) < 1 - δ)
    (hcomp : ∀ u : TangentSpace I x,
      (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ v : TangentSpace I x, ∑ i, g₀.inner x (e i) v ^ 2 = g₀.inner x v v)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (c : Fin d → ℝ) :
    ∑ k, (∑ a, c a * g₀.inner x (e k) (B a)) ^ 2 ≤
      (1 / (1 - δ)) * ∑ a, (c a) ^ 2 := by
  have h1 : ∀ k, (∑ a, c a * g₀.inner x (e k) (B a)) =
      g₀.inner x (e k) (∑ a, c a • B a) := by
    intro k
    rw [metric_inner_right_sum (I := I) (M := M) g₀ x (e k) c B]
  rw [Finset.sum_congr rfl (fun k _ => by rw [h1 k])]
  rw [hpars (∑ a, c a • B a)]
  have h2 := hcomp (∑ a, c a • B a)
  rw [metric_inner_orthonormal_pair (I := I) (M := M) g₁ x B hB c c] at h2
  have h3 : ∀ a, c a * c a = (c a) ^ 2 := fun a => (sq (c a)).symm
  rw [Finset.sum_congr rfl (fun a _ => h3 a)] at h2
  have h4 : g₀.inner x (∑ a, c a • B a) (∑ a, c a • B a) * (1 - δ) ≤
      ∑ a, (c a) ^ 2 := by nlinarith [h2]
  calc g₀.inner x (∑ a, c a • B a) (∑ a, c a • B a)
      ≤ (∑ a, (c a) ^ 2) / (1 - δ) := (le_div_iff₀ h1mδ).mpr h4
    _ = (1 / (1 - δ)) * ∑ a, (c a) ^ 2 := by ring

private lemma one_div_mul_pow_arith {t : ℝ} (ht : t ≠ 0) (D u : ℝ) :
    (1 / t) * (D * (u / t ^ 3)) = D * (u / t ^ 4) := by
  field_simp

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_curvatureActionMonomialTrace_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (W : Π b : M, Tensor0SSpace 2 I b) {δW : ℝ} (hδW0 : 0 ≤ δW)
    (hW : ∀ (y : M) (v w : TangentSpace I y),
      |Tensor0SSpace.eval (W y) ![v, w]| ≤
        δW * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w))
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x)) ≤
      (deTurckTermFibreConst (Module.finrank ℝ E) * (δW / (1 - δ) ^ 2)) ^ 2 := by
  classical
  have h1mδ : (0 : ℝ) < 1 - δ := by linarith
  obtain ⟨n, e, hn, horth, hpars, hriemannianFiberNormSq⟩ :=
    CurvatureOperator.Bounds.CovariantTwoTensor.exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
  have hnE : n = Module.finrank ℝ E := hn
  subst hnE
  have hcomp : ∀ u : TangentSpace I x,
      (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u := by
    intro u
    have h := hδP x u u
    have huu : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have heq : δ * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x u u) =
        δ * g₀.inner x u u := by
      rw [mul_assoc, Real.mul_self_sqrt huu]
    rw [heq] at h
    have hlb := (abs_le.mp h).1
    have hti := htie x u u
    nlinarith [hlb, hti]
  have hBackground1 : ∀ a b : Fin (Module.finrank ℝ E),
      g₁.inner x (smoothOrthoFrame (I := I) g₁ x a x)
        (smoothOrthoFrame (I := I) g₁ x b x) = if a = b then (1 : ℝ) else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g₁ x a b
  set Wm : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => Tensor0SSpace.eval (W x)
      ![smoothOrthoFrame (I := I) g₁ x a x,
        smoothOrthoFrame (I := I) g₁ x b x] with hWm_def
  set A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k a => g₀.inner x (e k) (smoothOrthoFrame (I := I) g₁ x a x) with hA_def
  set V : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l => ∑ a, ∑ b, Wm a b * (A k a * A l b) with hV_def
  have hcomp_eq : ∀ (K : Fin 4 → Fin (Module.finrank ℝ E))
      (J : Fin 2 → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J =
        V (K (σ.symm 0)) (K (σ.symm 1)) *
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
    intro K J
    have hcomp_eval : fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
        (Module.finrank ℝ E) e K J =
        Tensor0SSpace.eval
          ((DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x)
            (coframeS (I := I) (M := M) g₀ x 4 e K))
          (fun i => e (J i)) := by
      unfold fiberNormSqComponent coframeS
      rfl
    rw [hcomp_eval]
    rw [show DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x =
        DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
          (smoothOrthoFrame (I := I) g₁ x) x from rfl]
    rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_eval]
    have hterm : ∀ a b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
            (coframeS (I := I) (M := M) g₀ x 4 e K)
            (fun i => (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
              (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
                (fun i => e (J i))) : Fin 4 → TangentSpace I x) (σ i)) =
          (A (K (σ.symm 0)) a * A (K (σ.symm 1)) b) *
            ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
      intro a b
      set tup : Fin 4 → TangentSpace I x :=
        (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
          (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
            (fun i => e (J i))) : Fin 4 → TangentSpace I x) with htup_def
      have step1 : Tensor0SSpace.eval
          (coframeS (I := I) (M := M) g₀ x 4 e K) (fun i => tup (σ i)) =
          ∏ k : Fin 4, g₀.inner x (e (K k)) (tup (σ k)) :=
        coframeS_apply (I := I) (M := M) g₀ x 4 e K
          (fun i => tup (σ i))
      set f : Fin 4 → ℝ :=
        fun j => g₀.inner x (e (K (σ.symm j))) (tup j) with hf_def
      have step2 : (∏ k : Fin 4, g₀.inner x (e (K k)) (tup (σ k))) =
          ∏ i : Fin 4, f (σ i) :=
        Finset.prod_congr rfl (fun k _ => by
          simp only [hf_def, Equiv.symm_apply_apply])
      have step3 : (∏ i : Fin 4, f (σ i)) = ∏ j : Fin 4, f j := Equiv.prod_comp σ f
      have step4 : (∏ j : Fin 4, f j) = f 0 * f 1 * f 2 * f 3 := Fin.prod_univ_four f
      have hf0 : f 0 = A (K (σ.symm 0)) a := by
        simp only [hf_def]
        rfl
      have hf1 : f 1 = A (K (σ.symm 1)) b := by
        simp only [hf_def]
        rfl
      have hf2 : f 2 = if K (σ.symm 2) = J 0 then (1 : ℝ) else 0 := by
        simp only [hf_def]
        rw [show tup 2 = e (J 0) from rfl]
        exact horth (K (σ.symm 2)) (J 0)
      have hf3 : f 3 = if K (σ.symm 3) = J 1 then (1 : ℝ) else 0 := by
        simp only [hf_def]
        rw [show tup 3 = e (J 1) from rfl]
        exact horth (K (σ.symm 3)) (J 1)
      rw [step1, step2, step3, step4, hf0, hf1, hf2, hf3]
      ring
    have hsum_split : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval (W x)
            ![smoothOrthoFrame (I := I) g₁ x a x,
              smoothOrthoFrame (I := I) g₁ x b x] *
          Tensor0SSpace.eval
            (coframeS (I := I) (M := M) g₀ x 4 e K)
            (fun i => (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
              (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
                (fun i => e (J i))) : Fin 4 → TangentSpace I x) (σ i))) =
        V (K (σ.symm 0)) (K (σ.symm 1)) *
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
      have hper : ∀ a b : Fin (Module.finrank ℝ E),
          Tensor0SSpace.eval (W x)
              ![smoothOrthoFrame (I := I) g₁ x a x,
                smoothOrthoFrame (I := I) g₁ x b x] *
            Tensor0SSpace.eval
              (coframeS (I := I) (M := M) g₀ x 4 e K)
              (fun i => (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
                (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
                  (fun i => e (J i))) : Fin 4 → TangentSpace I x) (σ i)) =
          (Wm a b * (A (K (σ.symm 0)) a * A (K (σ.symm 1)) b)) *
            ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
        intro a b
        rw [hterm a b]
        rw [show Tensor0SSpace.eval (W x)
            ![smoothOrthoFrame (I := I) g₁ x a x,
              smoothOrthoFrame (I := I) g₁ x b x] = Wm a b from rfl]
        ring
      rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
        (fun b _ => hper a b))]
      rw [show V (K (σ.symm 0)) (K (σ.symm 1)) =
          ∑ a, ∑ b, Wm a b * (A (K (σ.symm 0)) a * A (K (σ.symm 1)) b) from rfl]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_mul])
    exact hsum_split
  have hJcollapse : ∀ K : Fin 4 → Fin (Module.finrank ℝ E),
      ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
        (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J) ^ 2 =
        (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 := by
    intro K
    have h1 : ∀ J : Fin 2 → Fin (Module.finrank ℝ E),
        (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J) ^ 2 =
        (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 *
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
      intro J
      rw [hcomp_eq K J]
      by_cases h2 : K (σ.symm 2) = J 0 <;> by_cases h3 : K (σ.symm 3) = J 1 <;>
        simp [h2, h3]
    rw [Finset.sum_congr rfl (fun J _ => h1 J), ← Finset.mul_sum]
    have hcount : ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
        ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
          (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) = 1 := by
      have h4 : ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) =
          ∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            ((if K (σ.symm 2) = p.1 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = p.2 then (1 : ℝ) else 0)) :=
        Fintype.sum_equiv (piFinTwoEquiv (fun _ : Fin 2 => Fin (Module.finrank ℝ E)))
          _ _ (fun J => rfl)
      rw [h4, Fintype.sum_prod_type]
      have h5 : ∀ j0 : Fin (Module.finrank ℝ E),
          (∑ j1 : Fin (Module.finrank ℝ E),
            (if K (σ.symm 2) = j0 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = j1 then (1 : ℝ) else 0)) =
          (if K (σ.symm 2) = j0 then (1 : ℝ) else 0) := by
        intro j0
        rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_one]
      rw [Finset.sum_congr rfl (fun j0 _ => h5 j0), Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _)]
    rw [hcount, mul_one]
  have hKcollapse : ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
      (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 =
      ((Module.finrank ℝ E : ℝ) ^ 2) * ∑ k, ∑ l, (V k l) ^ 2 := by
    have h1 : ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
        (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 =
        ∑ K : Fin 4 → Fin (Module.finrank ℝ E), (V (K 0) (K 1)) ^ 2 :=
      Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin (Module.finrank ℝ E))))
        (fun K => (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2)
        (fun K => (V (K 0) (K 1)) ^ 2) (fun K => rfl)
    rw [h1]
    exact sum_fun_fin_four_eval_zero_one (fun k l => (V k l) ^ 2)
  have hVsum : ∑ k, ∑ l, (V k l) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * (δW ^ 2 / (1 - δ) ^ 4) := by
    have hq_eq : ∀ (a l : Fin (Module.finrank ℝ E)),
        (∑ b, Wm a b * A l b) =
          g₀.inner x (e l) (∑ b, Wm a b • smoothOrthoFrame (I := I) g₁ x b x) := by
      intro a l
      rw [metric_inner_right_sum (I := I) (M := M) g₀ x (e l) (Wm a)
        (fun b => smoothOrthoFrame (I := I) g₁ x b x)]
    have hV_swap : ∀ k l, V k l = ∑ a, (∑ b, Wm a b * A l b) * A k a := by
      intro k l
      rw [show V k l = ∑ a, ∑ b, Wm a b * (A k a * A l b) from rfl]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    have hcol : ∀ l : Fin (Module.finrank ℝ E),
        ∑ k, (V k l) ^ 2 ≤ (1 / (1 - δ)) * ∑ a, (∑ b, Wm a b * A l b) ^ 2 := by
      intro l
      rw [Finset.sum_congr rfl (fun k _ => by rw [hV_swap k l])]
      exact sum_sq_component_le_of_orthonormal (I := I) (M := M) g₀ g₁ x h1mδ hcomp
        e hpars (fun a => smoothOrthoFrame (I := I) g₁ x a x) hBackground1
        (fun a => ∑ b, Wm a b * A l b)
    have hrow_col : ∀ a : Fin (Module.finrank ℝ E),
        ∑ l, (∑ b, Wm a b * A l b) ^ 2 ≤ δW ^ 2 / (1 - δ) ^ 3 := by
      intro a
      rw [Finset.sum_congr rfl (fun l _ => by rw [hq_eq a l])]
      rw [hpars (∑ b, Wm a b • smoothOrthoFrame (I := I) g₁ x b x)]
      exact DifferentialGeometry.Geometry.Operator.Tensor.weight_row_g0norm_le
        (I := I) (M := M) g₀ g₁ x h1mδ hδW0 hcomp
        (fun a => smoothOrthoFrame (I := I) g₁ x a x) hBackground1 (W x) (hW x) a
    calc ∑ k, ∑ l, (V k l) ^ 2 = ∑ l, ∑ k, (V k l) ^ 2 := Finset.sum_comm
      _ ≤ ∑ l : Fin (Module.finrank ℝ E),
            (1 / (1 - δ)) * ∑ a, (∑ b, Wm a b * A l b) ^ 2 :=
          Finset.sum_le_sum (fun l _ => hcol l)
      _ = (1 / (1 - δ)) * ∑ a, ∑ l, (∑ b, Wm a b * A l b) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / (1 - δ)) * ∑ _a : Fin (Module.finrank ℝ E), δW ^ 2 / (1 - δ) ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum (fun a _ => hrow_col a)
      _ = (Module.finrank ℝ E : ℝ) * (δW ^ 2 / (1 - δ) ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact one_div_mul_pow_arith (ne_of_gt h1mδ) _ _
  have hriemannianFiberNormSq_eq := hriemannianFiberNormSq
    (show TensorRSSpace 4 2 I x from
      TensorRSSpace.ofCLM
        (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
  rw [hriemannianFiberNormSq_eq]
  have hsummand : ∀ (K : Fin 4 → Fin (Module.finrank ℝ E))
      (J : Fin 2 → Fin (Module.finrank ℝ E)),
      fiberNormSqSummand (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
        (Module.finrank ℝ E) e K J =
      (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
        (Module.finrank ℝ E) e K J) ^ 2 :=
    fun K J => fiberNormSqSummand_eq_component_sq (I := I) (M := M) g₀ x 4 2 _ _ e K J
  calc ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
        ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
        fiberNormSqSummand (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J
      = ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
          (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 := by
        refine Finset.sum_congr rfl (fun K _ => ?_)
        rw [Finset.sum_congr rfl (fun J _ => hsummand K J)]
        exact hJcollapse K
    _ = ((Module.finrank ℝ E : ℝ) ^ 2) * ∑ k, ∑ l, (V k l) ^ 2 := hKcollapse
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 2) *
          ((Module.finrank ℝ E : ℝ) * (δW ^ 2 / (1 - δ) ^ 4)) := by
        refine mul_le_mul_of_nonneg_left hVsum (by positivity)
    _ = (deTurckTermFibreConst (Module.finrank ℝ E) * (δW / (1 - δ) ^ 2)) ^ 2 := by
        rw [mul_pow, sq_de_turck_term_fibre_const, div_pow]
        ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_curvatureDecompositionMonomialBiContrFib_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδP : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δ)
    (W : Π b : M, Tensor0SSpace 2 I b) {δW : ℝ} (hδW0 : 0 ≤ δW)
    (hW : ∀ (y : M) (v w : TangentSpace I y),
      |Tensor0SSpace.eval (W y) ![v, w]| ≤
        δW * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w))
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialBiContrFib (I := I) (M := M) g₁ W σ x)) ≤
      (deTurckTermFibreConst (Module.finrank ℝ E) * (δW / (1 - δ) ^ 2)) ^ 2 := by
  simpa only [DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialBiContrFib] using
    riemannianFiberNormSq_curvatureActionMonomialTrace_le
      (I := I) (M := M) g₀ g₁ P htie hδ1 hδP W hδW0 hW σ x




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Curvature

end
