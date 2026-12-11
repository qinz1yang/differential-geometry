module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
public import DifferentialGeometry.Analysis.FunctionalAnalysis.TensorField.FlatEvaluation
import all DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.VectorBundle.Constructions
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds.Tensor04EvalBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.ComparisonEndomorphismCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.Defs

@[expose] public section

open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic
  metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local instance tensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma fiberNormSqComponent_sharpFlatEndoCc
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 1 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) n e K J =
      g₀.inner x
        (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))) (e (J 0)) := by
  rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) n e K J =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) g₀ g₁).toSection x)
        (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => e (J k)) from rfl]
  rw [FunctionalAnalysis.TensorField.coframeS_one_eq_g0FlatCLM (I := I) (M := M) g₀ x e K]
  rw [sharpFlatEndoCc_toSection]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        TensorRSSpace.ofCLM
          ((DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x).comp (inverseMetricSharpFib (I := I) g₁ x)))
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x
        (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))) from rfl]
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x
        (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))))
        (fun k => e (J k)) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))))
        (e (J 0)) from by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply]
    rfl]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₀ x
    (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))) (e (J 0))]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_sharpFlatEndoCc_le_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤
      ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
  classical
  have hceil0 : 0 < 1 - δ₀ := by linarith
  have hcoeff : 0 < 1 - δ := by linarith
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 1 x
    ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) e bse hnE hbse horth]
  have hinv_le : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]; linarith
  have hinv₀_nn : 0 ≤ 1 / (1 - δ₀) := by positivity
  have heach : ∀ (K J : Fin 1 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) n e K J) ^ 2 ≤
        (1 / (1 - δ₀)) ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_sharpFlatEndoCc (I := I) (M := M) g₀ g₁ x e K J]
    set u : TangentSpace I x :=
      inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x u (e (J 0))
    have hJJ : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    rw [hJJ, mul_one] at hcs
    have hsfib := norm_inverseMetricSharpFib_g0Flat_le
      (I := I) (M := M) g₀ g₁ (ccTensorBilinSymm (I := I) g₀ T) hg₁
      (by linarith : δ < 1) hδ0 hbound x (e (K 0))
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, Real.sqrt_one, mul_one] at hsfib
    rw [← hu_def] at hsfib
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have huu_le : g₀.inner x u u ≤ (1 / (1 - δ₀)) ^ 2 := by
      rw [← hsqrt_eq]
      have hsfib' : Real.sqrt (g₀.inner x u u) ≤ 1 / (1 - δ₀) := le_trans hsfib hinv_le
      have := mul_self_le_mul_self hsqrt_nn hsfib'
      nlinarith [this, hsfib', hinv₀_nn]
    calc (g₀.inner x u (e (J 0))) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (1 / (1 - δ₀)) ^ 2 := huu_le
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 1
          ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 1 → Fin n, (1 / (1 - δ₀)) ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 1 → Fin n) : ℝ) *
        (1 / (1 - δ₀)) ^ 2 := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = ((Module.finrank ℝ E : ℝ)) ^ 2 * (1 / (1 - δ₀)) ^ 2 := by
        simp only [Fintype.card_fun, Fintype.card_fin, pow_one]
        rw [← hnE]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma g0_inner_sharpFlatRaiseEndo_eq_g1
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    g₀.inner x (sharpFlatRaiseEndo (I := I) g₀ g₁ x v) w = g₁.inner x v w := by
  rw [sharpFlatRaiseEndo_apply]
  rw [inverseMetricSharpFib_inner (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x v) w]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₁ x v w]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma g1_self_upper_bound
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) (v : TangentSpace I x) :
    g₁.inner x v v ≤ (1 + δ) * g₀.inner x v v := by
  have hgate := hbound x v v
  have hnn : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hsq : Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) = g₀.inner x v v := by
    rw [← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
  have habs : |ccTensorBilinSymm (I := I) g₀ T x v v| ≤ δ * g₀.inner x v v := by
    calc |ccTensorBilinSymm (I := I) g₀ T x v v|
        ≤ δ * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) := hgate
      _ = δ * (Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v)) := by ring
      _ = δ * g₀.inner x v v := by rw [hsq]
  have hle : ccTensorBilinSymm (I := I) g₀ T x v v ≤ δ * g₀.inner x v v :=
    le_trans (le_abs_self _) habs
  rw [h x v v]
  linarith [hle]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem sqrt_inner_sharpFlatRaiseEndo_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) (v : TangentSpace I x) :
    Real.sqrt (g₀.inner x (sharpFlatRaiseEndo (I := I) g₀ g₁ x v)
        (sharpFlatRaiseEndo (I := I) g₀ g₁ x v))
      ≤ (1 + δ) * Real.sqrt (g₀.inner x v v) := by
  set p : TangentSpace I x := sharpFlatRaiseEndo (I := I) g₀ g₁ x v with hp_def
  set Np : ℝ := Real.sqrt (g₀.inner x p p) with hNp_def
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv_def
  have hNp_nn : 0 ≤ Np := Real.sqrt_nonneg _
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hpp_nn : 0 ≤ g₀.inner x p p := metric_inner_self_nonneg (I := I) (M := M) g₀ x p
  have hvv_nn : 0 ≤ g₀.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₀ x v
  have hNp_sq : Np * Np = g₀.inner x p p := by
    rw [hNp_def, ← Real.sqrt_mul hpp_nn, Real.sqrt_mul_self hpp_nn]
  have h1delta_nn : 0 ≤ 1 + δ := by linarith
  have hpp_eq : g₀.inner x p p = g₁.inner x v p := by
    rw [hp_def]
    rw [g0_inner_sharpFlatRaiseEndo_eq_g1 (I := I) g₀ g₁ x v p]
  have hg1cs : g₁.inner x v p ≤
      Real.sqrt (g₁.inner x v v) * Real.sqrt (g₁.inner x p p) := by
    have habs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₁ x v p
    exact le_trans (le_abs_self _) habs
  have hg1vv := g1_self_upper_bound (I := I) g₀ g₁ T h hbound x v
  have hg1pp := g1_self_upper_bound (I := I) g₀ g₁ T h hbound x p
  have hg1vv_nn : 0 ≤ g₁.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g₁ x v
  have hg1pp_nn : 0 ≤ g₁.inner x p p := metric_inner_self_nonneg (I := I) (M := M) g₁ x p
  have hsqrt_g1vv : Real.sqrt (g₁.inner x v v) ≤ Real.sqrt ((1 + δ) * g₀.inner x v v) :=
    Real.sqrt_le_sqrt hg1vv
  have hsqrt_g1pp : Real.sqrt (g₁.inner x p p) ≤ Real.sqrt ((1 + δ) * g₀.inner x p p) :=
    Real.sqrt_le_sqrt hg1pp
  have hsplit_vv : Real.sqrt ((1 + δ) * g₀.inner x v v) =
      Real.sqrt (1 + δ) * Nv := by
    rw [Real.sqrt_mul h1delta_nn, hNv_def]
  have hsplit_pp : Real.sqrt ((1 + δ) * g₀.inner x p p) =
      Real.sqrt (1 + δ) * Np := by
    rw [Real.sqrt_mul h1delta_nn, hNp_def]
  have hroot_sq : Real.sqrt (1 + δ) * Real.sqrt (1 + δ) = 1 + δ := by
    rw [← Real.sqrt_mul h1delta_nn, Real.sqrt_mul_self h1delta_nn]
  have hroot_nn : 0 ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have hchain : g₀.inner x p p ≤ (1 + δ) * Nv * Np := by
    calc g₀.inner x p p = g₁.inner x v p := hpp_eq
      _ ≤ Real.sqrt (g₁.inner x v v) * Real.sqrt (g₁.inner x p p) := hg1cs
      _ ≤ (Real.sqrt (1 + δ) * Nv) * (Real.sqrt (1 + δ) * Np) := by
          rw [← hsplit_vv, ← hsplit_pp]
          exact mul_le_mul hsqrt_g1vv hsqrt_g1pp (Real.sqrt_nonneg _)
            (le_trans (Real.sqrt_nonneg _) hsqrt_g1vv)
      _ = (1 + δ) * Nv * Np := by
          rw [show (Real.sqrt (1 + δ) * Nv) * (Real.sqrt (1 + δ) * Np)
              = (Real.sqrt (1 + δ) * Real.sqrt (1 + δ)) * (Nv * Np) from by ring]
          rw [hroot_sq]; ring
  rw [← hNp_sq] at hchain
  rcases eq_or_lt_of_le hNp_nn with hNp0 | hNppos
  · rw [← hNp0]
    exact mul_nonneg h1delta_nn hNv_nn
  · exact le_of_mul_le_mul_right hchain hNppos

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_raisedKoszul
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        ((raisedKoszul (I := I) g₀ g₁).toSection x) n e K J =
      g₀.inner x (e (K 0))
        (sharpFlatRaiseEndo (I := I) g₀ g₁ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1)))) := by
  rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        ((raisedKoszul (I := I) g₀ g₁).toSection x) n e K J =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (raisedKoszul (I := I) g₀ g₁).toSection x)
        (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => e (J k)) from rfl]
  rw [FunctionalAnalysis.TensorField.coframeS_one_eq_g0FlatCLM (I := I) (M := M) g₀ x e K]
  rw [raisedKoszul_toSection]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
      = raisedKoszulPairing (I := I) g₀ g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) from rfl]
  rw [show (raisedKoszulPairing (I := I) g₀ g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))))
        (fun k => e (J k))
      = (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
          (fun _ : Fin 1 => raisedKoszulVec (I := I) g₀ g₁ x (e (J 0)) (e (J 1))) from rfl]
  rw [raisedKoszulVec_apply]
  rw [sharpFlatRaiseEndo_apply]
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
        (fun _ : Fin 1 => inverseMetricSharpFib (I := I) g₀ x
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1))))) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
        (inverseMetricSharpFib (I := I) g₀ x
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1)))))
      from (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) (x := x) _ _).symm]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₀ x (e (K 0))]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_raisedKoszul_le_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((raisedKoszul (I := I) g₀ g₁).toSection x) ≤
        C ^ 2 * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * ((1 + δ₀) * C₀), by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  have hδ_lt1 : δ < 1 := by linarith
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 2 x
    ((raisedKoszul (I := I) g₀ g₁).toSection x) e bse hnE hbse horth]
  have heach : ∀ (K : Fin 1 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        ((raisedKoszul (I := I) g₀ g₁).toSection x) n e K J) ^ 2 ≤
        ((1 + δ₀) * C₀) ^ 2 * G ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_raisedKoszul (I := I) (M := M) g₀ g₁ x e K J]
    set d : TangentSpace I x :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1)) with hd_def
    set u : TangentSpace I x := sharpFlatRaiseEndo (I := I) g₀ g₁ x d with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, one_mul] at hcs
    have hrev := sqrt_inner_sharpFlatRaiseEndo_le (I := I) g₀ g₁ T h hδ0 hbound x d
    rw [← hu_def] at hrev
    have hconn := hpw g₁ T h hδ hδ0 hbound x (e (J 0)) (e (J 1))
    have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
    rw [hJ0, hJ1, Real.sqrt_one, mul_one, mul_one, ← hG_def, ← hd_def] at hconn
    have hd_sqrt_nn : 0 ≤ Real.sqrt (g₀.inner x d d) := Real.sqrt_nonneg _
    have h1delta_nn : 0 ≤ 1 + δ := by linarith
    have hconn' : (1 + δ) * Real.sqrt (g₀.inner x d d) ≤ (1 + δ₀) * (C₀ * G) := by
      have hstep1 : (1 + δ) * Real.sqrt (g₀.inner x d d) ≤ (1 + δ) * (C₀ * G) :=
        mul_le_mul_of_nonneg_left hconn h1delta_nn
      have hstep2 : (1 + δ) * (C₀ * G) ≤ (1 + δ₀) * (C₀ * G) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC₀0 hG_nn)
      exact le_trans hstep1 hstep2
    have hu_sqrt_le : Real.sqrt (g₀.inner x u u) ≤ (1 + δ₀) * (C₀ * G) :=
      le_trans hrev hconn'
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u := Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have hrhs_nn : 0 ≤ (1 + δ₀) * (C₀ * G) := by positivity
    have huu_le : g₀.inner x u u ≤ ((1 + δ₀) * C₀ * G) ^ 2 := by
      rw [← hsqrt_eq]
      simpa only [pow_two, mul_assoc] using mul_self_le_mul_self hsqrt_nn hu_sqrt_le
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ ((1 + δ₀) * C₀ * G) ^ 2 := huu_le
      _ = ((1 + δ₀) * C₀) ^ 2 * G ^ 2 := by ring
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
          ((raisedKoszul (I := I) g₀ g₁).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n, ((1 + δ₀) * C₀) ^ 2 * G ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ) *
        (((1 + δ₀) * C₀) ^ 2 * G ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * ((1 + δ₀) * C₀)) ^ 2 * G ^ 2 := by
        have hcard : (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ)
            = (n : ℝ) ^ 3 := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin]
          push_cast
          ring
        rw [hcard, ← hnE]
        have hsq : Real.sqrt ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 3 :=
          Real.sq_sqrt (by positivity)
        rw [show (Real.sqrt ((n : ℝ) ^ 3) * ((1 + δ₀) * C₀)) ^ 2 * G ^ 2
            = Real.sqrt ((n : ℝ) ^ 3) ^ 2 * (((1 + δ₀) * C₀) ^ 2 * G ^ 2) from by ring]
        rw [hsq]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma fiberNormSqComponent_covGrad_raisedKoszul
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 3 → Fin n)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hXx : X x = e (J 0)) (hYx : Y x = e (J 1)) (hZx : Z x = e (J 2)) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 3
        ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x) n e K J =
      g₀.inner x (e (K 0))
        (covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x) := by
  classical
  obtain ⟨om, hom⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := Tensor0SModel 1 ℝ E) (V := fun y : M => Tensor0SSpace 1 I y)
    (n := (⊤ : ℕ∞)) x (coframeS (I := I) (M := M) g₀ x 1 e K)
  have homx : om x = coframeS (I := I) (M := M) g₀ x 1 e K := hom
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x 1 3
        ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x) n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x)
          (om x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 1 3
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x) n e K J =
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x)
          (coframeS (I := I) (M := M) g₀ x 1 e K))
          (fun k => e (J k)) from rfl]
    rw [← homx]
    rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x)
          (om x))
          (fun k => e (J k)) =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x)
            (om x))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) from by
      rw [Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.eval_eq]]
    congr 1
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [Fin.cons_zero, hXx]
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_succ, Fin.cons_zero, hYx,
          show (Fin.succ 0 : Fin 3) = 1 from rfl]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · rw [Fin.cons_succ, Fin.cons_succ]
          rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)] : Fin 1 → E) 0 =
            tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x) from rfl, hZx,
            show ((Fin.succ 0).succ : Fin 3) = 2 from rfl]
        · exact j'.elim0
  rw [hcomp]
  rw [raisedKoszul_covGrad_eq_covDerivRaisedKoszulVec (I := I) g₀ g₁ om X Y Z x]
  rw [homx, FunctionalAnalysis.TensorField.coframeS_one_eq_g0FlatCLM (I := I) (M := M) g₀ x e K]
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
        (fun _ : Fin 1 => covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
        (covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x) from
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) (x := x) _ _).symm]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₀ x (e (K 0))]

def sharpFlatRaiseEndoField (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) where
  toFun := fun x : M => sharpFlatRaiseEndo (I := I) g₀ g₁ x
  contMDiff_toFun := sharpFlatRaiseEndo_contMDiff (I := I) g₀ g₁

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma sharpFlatRaiseEndoField_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ x) =
      sharpFlatRaiseEndo (I := I) g₀ g₁ x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma covDerivRaisedKoszulVec_eq_endoCov_add_sharpFlat
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x =
      ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
          (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x))
      + sharpFlatRaiseEndo (I := I) g₀ g₁ x
          (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) := by
  classical
  set S : Π b : M, TangentSpace I b →L[ℝ] TangentSpace I b :=
    fun b => sharpFlatRaiseEndo (I := I) g₀ g₁ b with hS_def
  have hDsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))) :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g₀ Y.contMDiff Z.contMDiff
  set Dsec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b), hDsm⟩ with hDsec_def
  have hDsecx : Dsec x = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x) := rfl
  have hLeib := OperatorField.Calculus.endoCovariantDerivative_apply (I := I) (M := M) g₀
    (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) Dsec x (X x)
  have hΛapp : (fun y : M => (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Dsec y)) =
      (fun y : M => raisedKoszulVec (I := I) g₀ g₁ y (Y y) (Z y)) := by
    funext y
    rw [sharpFlatRaiseEndoField_apply, hDsec_def]
    change sharpFlatRaiseEndo (I := I) g₀ g₁ y
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ y (Y y) (Z y)) = _
    rw [raisedKoszulVec]
  rw [hΛapp] at hLeib
  rw [sharpFlatRaiseEndoField_apply, hDsecx] at hLeib
  rw [covDerivRaisedKoszulVec]
  have hgrad_eq : (leviCivitaConnection (I := I) g₀).toFun
        (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x (X x) =
      ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
          (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x))
      + sharpFlatRaiseEndo (I := I) g₀ g₁ x
          ((leviCivitaConnection (I := I) g₀).toFun (fun b => Dsec b) x (X x)) := by
    have h : ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
          (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)) =
        (leviCivitaConnection (I := I) g₀).toFun
            (fun b => raisedKoszulVec (I := I) g₀ g₁ b (Y b) (Z b)) x (X x) -
          sharpFlatRaiseEndo (I := I) g₀ g₁ x
            ((leviCivitaConnection (I := I) g₀).toFun (fun b => Dsec b) x (X x)) := hLeib
    rw [h]; abel
  rw [hgrad_eq]
  set ET : TangentSpace I x :=
    ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)) with hET_def
  set gradY : TangentSpace I x :=
    (leviCivitaConnection (I := I) g₀).toFun (fun b => Y b) x (X x) with hgradY_def
  set gradZ : TangentSpace I x :=
    (leviCivitaConnection (I := I) g₀).toFun (fun b => Z b) x (X x) with hgradZ_def
  set gradD : TangentSpace I x :=
    (leviCivitaConnection (I := I) g₀).toFun (fun b => Dsec b) x (X x) with hgradD_def
  have hrkY : raisedKoszulVec (I := I) g₀ g₁ x gradY (Z x) =
      sharpFlatRaiseEndo (I := I) g₀ g₁ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x gradY (Z x)) := by
    rw [raisedKoszulVec]
  have hrkZ : raisedKoszulVec (I := I) g₀ g₁ x (Y x) gradZ =
      sharpFlatRaiseEndo (I := I) g₀ g₁ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) gradZ) := by
    rw [raisedKoszulVec]
  rw [hrkY, hrkZ]
  have hcollapse :
      ET + sharpFlatRaiseEndo (I := I) g₀ g₁ x gradD
        - sharpFlatRaiseEndo (I := I) g₀ g₁ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x gradY (Z x))
        - sharpFlatRaiseEndo (I := I) g₀ g₁ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) gradZ) =
      ET + sharpFlatRaiseEndo (I := I) g₀ g₁ x
          (gradD - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x gradY (Z x)
            - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) gradZ) := by
    rw [map_sub, map_sub]; abel
  rw [hcollapse]
  congr 1
  rw [covDerivConnectionDifference, covDerivDiff]
  have hdiffSec_x : diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₁)
        (fun b => Z b) (fun b => Y b) = fun b => Dsec b := by
    funext b
    rw [diffSec]
    rfl
  rw [hdiffSec_x, ← hgradD_def]
  have hcovApplyZ : covApply (leviCivitaConnection (I := I) g₀) (fun b => X b) (fun b => Z b) x = gradZ := by
    rw [covApply_apply, hgradZ_def]
  have hcovApplyY : covApply (leviCivitaConnection (I := I) g₀) (fun b => X b) (fun b => Y b) x = gradY := by
    rw [covApply_apply, hgradY_def]
  rw [hcovApplyZ, hcovApplyY]
  rw [show CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
        (Y x) gradZ = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) gradZ from rfl]
  rw [show CovariantDerivative.difference (leviCivitaConnection (I := I) g₁) (leviCivitaConnection (I := I) g₀) x
        gradY (Z x) = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x gradY (Z x) from rfl]
  abel_nf

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem endoCov_sharpFlatRaiseField_apply
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x v) (Y x) =
      inverseMetricSharpFib (I := I) g₀ x
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
            ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
              (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ b (Y b))) x v))
        - inverseMetricSharpFib (I := I) g₀ x
            (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x ((leviCivitaConnection (I := I) g₀).toFun (fun y : M => Y y) x v)) := by
  classical
  set β : Π b : M, Tensor0SSpace 1 I b := fun b : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ b (Y b) with hβdef
  set gradY : TangentSpace I x := (leviCivitaConnection (I := I) g₀).toFun (fun y : M => Y y) x v with hgradY
  have hΛval : ∀ y : M, (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y) =
      (inverseMetricSharpFib (I := I) g₀ y) (β y) := by
    intro y
    rw [hβdef, sharpFlatRaiseEndoField_apply]
    exact sharpFlatRaiseEndo_apply (I := I) g₀ g₁ y (Y y)
  have hβ₀ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) g₀ y) (β y))) x := by
    have hcong : (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) g₀ y) (β y))) =
        (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
          ((sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y))) := by
      funext y; rw [hΛval y]
    rw [hcong]
    exact (endoApplySection_contMDiff_aux (I := I) (M := M)
      (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) Y x).mdifferentiableAt (by norm_num)
  have hLeibniz := OperatorField.Calculus.endoCovariantDerivative_apply (I := I) (M := M) g₀
    (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) Y x v
  rw [hLeibniz]
  have hsplit : (leviCivitaConnection (I := I) g₀)
        (fun y : M => (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y)) x v =
      inverseMetricSharpFib (I := I) g₀ x
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I)
          ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun
            (fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (β b)) x v)) := by
    have hfun : (fun y : M => (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y)) =
        (fun b : M => (inverseMetricSharpFib (I := I) g₀ b) (β b)) := by
      funext y; rw [hΛval y]
    have hB := inverseMetricSharpField_covGrad_eq_zero (I := I) g₀ β hβ₀ v
    have hop : (leviCivitaConnection (I := I) g₀).toFun
          (fun y : M => (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y)) x =
        (leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => (inverseMetricSharpFib (I := I) g₀ b) (β b)) x := by
      rw [hfun]
    have hopv := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x => L v) hop
    rw [show (leviCivitaConnection (I := I) g₀)
          (fun y : M => (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y)) x v =
        (leviCivitaConnection (I := I) g₀).toFun
          (fun y : M => (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ y) (Y y)) x v from rfl]
    rw [hopv, hB]
  rw [hsplit]
  have hΛx : (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁ x) gradY =
      inverseMetricSharpFib (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x gradY) := by
    rw [sharpFlatRaiseEndoField_apply]
    exact sharpFlatRaiseEndo_apply (I := I) g₀ g₁ x gradY
  rw [show (leviCivitaConnection (I := I) g₀) (fun y => Y y) x v = gradY from rfl, hΛx]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem g0_inner_endoCov_sharpFlatRaise_eq
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v z : TangentSpace I x) :
    g₀.inner x
        (((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
          (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x v) (Y x)) z =
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) v) z
        + g₁.inner x (Y x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) := by
  classical
  rw [endoCov_sharpFlatRaiseField_apply (I := I) (M := M) g₀ g₁ Y x v]
  set θ : Π b : M, TangentSpace I b →L[ℝ] ℝ :=
    fun b : M => DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ b (Y b)) with hθdef
  set gradY₀ : TangentSpace I x := (leviCivitaConnection (I := I) g₀).toFun (fun y : M => Y y) x v with hgY0
  have hA : g₀.inner x
      (inverseMetricSharpFib (I := I) g₀ x
        (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun θ x v))) z =
      ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun θ x v) z := by
    rw [inverseMetricSharpFib_inner (I := I) g₀ x _ z, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent]
    rfl
  have hBb : g₀.inner x
      (inverseMetricSharpFib (I := I) g₀ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x gradY₀)) z =
      g₁.inner x gradY₀ z := by
    rw [inverseMetricSharpFib_inner (I := I) g₀ x _ z, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
      DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₁ x gradY₀ z]
  rw [map_sub, sub_apply, hA, hBb]
  have hθmd : MDiffAtCotangent (I := I) θ x := mdiffAtCotangent_cotangentToCLM_g0FlatCLM (I := I) g₁ Y x
  have hsplit := cotangentCov_leviCivita_connectionDifference (I := I) g₀ g₁ hθmd v z
  have hflatθ : θ = metricFlat (I := I) g₁ (fun b => Y b) := by
    funext b
    apply ContinuousLinearMap.ext
    intro w
    rw [hθdef, metricFlat_apply]
    change DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ b (Y b)) w = _
    exact DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₁ b (Y b) w
  have hdual := cotangentCov_metricDuality (I := I) g₁
    (X := fun b => Y b) (Y.contMDiff.mdifferentiableAt (by norm_num)) v z
  rw [← hflatθ] at hdual
  set gradY₁ : TangentSpace I x := (leviCivitaConnection (I := I) g₁).toFun (fun b => Y b) x v with hgY1
  have hθval : θ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) =
      g₁.inner x (Y x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) := by
    rw [hθdef]
    change DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x (Y x))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) = _
    rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM (I := I) g₁ x (Y x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v)]
  have hcg0 : ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun θ x v) z =
      g₁.inner x gradY₁ z + g₁.inner x (Y x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) := by
    have hstep : ((cotangentCov (leviCivitaConnection (I := I) g₀)).toFun θ x v) z =
        ((cotangentCov (leviCivitaConnection (I := I) g₁)).toFun θ x v) z
          + θ x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v) := by linarith [hsplit]
    rw [hstep, hdual, hθval]
  rw [hcg0]
  have hconnY : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) v = gradY₁ - gradY₀ := by
    have hca := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ (σ := fun b => Y b)
      (Y.contMDiff.mdifferentiableAt (by norm_num)) v
    rw [hgY1, hgY0]
    exact hca
  rw [hconnY, map_sub, sub_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_g1_le_sqrt_g0_of_realize
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ}
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) (a : TangentSpace I x) :
    Real.sqrt (g₁.inner x a a) ≤ Real.sqrt (1 + δ) * Real.sqrt (g₀.inner x a a) := by
  have hub := g1_self_upper_bound (I := I) g₀ g₁ T h hbound x a
  have hnn : 0 ≤ g₀.inner x a a := metric_inner_self_nonneg (I := I) (M := M) g₀ x a
  have hg1nn : 0 ≤ g₁.inner x a a := metric_inner_self_nonneg (I := I) (M := M) g₁ x a
  rcases le_or_gt (1 + δ) 0 with hd | hd
  · have hle0 : g₁.inner x a a ≤ 0 := le_trans hub (mul_nonpos_of_nonpos_of_nonneg hd hnn)
    have hg1z : g₁.inner x a a = 0 := le_antisymm hle0 hg1nn
    rw [hg1z, Real.sqrt_zero]
    positivity
  · calc Real.sqrt (g₁.inner x a a)
        ≤ Real.sqrt ((1 + δ) * g₀.inner x a a) := Real.sqrt_le_sqrt hub
      _ = Real.sqrt (1 + δ) * Real.sqrt (g₀.inner x a a) := by
          rw [Real.sqrt_mul (le_of_lt hd)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma abs_g1_inner_le_one_add_delta_mul_sqrt_g0
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) (u v : TangentSpace I x) :
    |g₁.inner x u v| ≤
      (1 + δ) * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v) := by
  have hu := sqrt_g1_le_sqrt_g0_of_realize (I := I) g₀ g₁ T h hbound x u
  have hv := sqrt_g1_le_sqrt_g0_of_realize (I := I) g₀ g₁ T h hbound x v
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₁ x u v
  have h1δ_nn : 0 ≤ 1 + δ := by linarith
  have hroot_nn : 0 ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  calc |g₁.inner x u v|
      ≤ Real.sqrt (g₁.inner x u u) * Real.sqrt (g₁.inner x v v) := hcs
    _ ≤ (Real.sqrt (1 + δ) * Real.sqrt (g₀.inner x u u)) *
          (Real.sqrt (1 + δ) * Real.sqrt (g₀.inner x v v)) := by
        refine mul_le_mul hu hv (Real.sqrt_nonneg _) ?_
        exact mul_nonneg hroot_nn (Real.sqrt_nonneg _)
    _ = (1 + δ) * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v) := by
        rw [show (Real.sqrt (1 + δ) * Real.sqrt (g₀.inner x u u)) *
              (Real.sqrt (1 + δ) * Real.sqrt (g₀.inner x v v)) =
            (Real.sqrt (1 + δ) * Real.sqrt (1 + δ)) *
              (Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x v v)) from by ring,
          Real.mul_self_sqrt h1δ_nn]
        ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma connectionDifference_quadratic_inner_bounds
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (C G : ℝ) (hC0 : 0 ≤ C) (hG0 : 0 ≤ G)
    (x : M)
    (hpw : ∀ v w : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        C * G * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w))
    (X Y Z ζ : TangentSpace I x) :
    |g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Y Z)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ X)| ≤
      (1 + δ) * C ^ 2 * G ^ 2 *
        Real.sqrt (g₀.inner x X X) * Real.sqrt (g₀.inner x Y Y) *
          Real.sqrt (g₀.inner x Z Z) * Real.sqrt (g₀.inner x ζ ζ) ∧
    |g₁.inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Y Z) X) ζ| ≤
      (1 + δ) * C ^ 2 * G ^ 2 *
        Real.sqrt (g₀.inner x X X) * Real.sqrt (g₀.inner x Y Y) *
          Real.sqrt (g₀.inner x Z Z) * Real.sqrt (g₀.inner x ζ ζ) := by
  set NX : ℝ := Real.sqrt (g₀.inner x X X)
  set NY : ℝ := Real.sqrt (g₀.inner x Y Y)
  set NZ : ℝ := Real.sqrt (g₀.inner x Z Z)
  set Nζ : ℝ := Real.sqrt (g₀.inner x ζ ζ)
  have hNX0 : 0 ≤ NX := Real.sqrt_nonneg _
  have hNY0 : 0 ≤ NY := Real.sqrt_nonneg _
  have hNZ0 : 0 ≤ NZ := Real.sqrt_nonneg _
  have hNζ0 : 0 ≤ Nζ := Real.sqrt_nonneg _
  have h1δ0 : 0 ≤ 1 + δ := by linarith
  set cYZ : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x Y Z
  set cζX : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ X
  set cWX : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x cYZ X
  have hcYZ : Real.sqrt (g₀.inner x cYZ cYZ) ≤ C * G * NY * NZ := by
    simpa only [cYZ, NY, NZ] using hpw Y Z
  have hcζX : Real.sqrt (g₀.inner x cζX cζX) ≤ C * G * Nζ * NX := by
    simpa only [cζX, Nζ, NX] using hpw ζ X
  have hcWX : Real.sqrt (g₀.inner x cWX cWX) ≤ C * G * (C * G * NY * NZ) * NX := by
    have hraw := hpw cYZ X
    change Real.sqrt (g₀.inner x cWX cWX) ≤
      C * G * Real.sqrt (g₀.inner x cYZ cYZ) * NX at hraw
    refine hraw.trans ?_
    apply mul_le_mul_of_nonneg_right _ hNX0
    exact mul_le_mul_of_nonneg_left hcYZ (mul_nonneg hC0 hG0)
  have hT2 : |g₁.inner x cYZ cζX| ≤
      (1 + δ) * C ^ 2 * G ^ 2 * NX * NY * NZ * Nζ := by
    have hbase := abs_g1_inner_le_one_add_delta_mul_sqrt_g0
      (I := I) g₀ g₁ T h hδ0 hbound x cYZ cζX
    have hp : Real.sqrt (g₀.inner x cYZ cYZ) * Real.sqrt (g₀.inner x cζX cζX) ≤
        (C * G * NY * NZ) * (C * G * Nζ * NX) :=
      mul_le_mul hcYZ hcζX (Real.sqrt_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hC0 hG0) hNY0) hNZ0)
    have hc := mul_le_mul_of_nonneg_left hp h1δ0
    calc |g₁.inner x cYZ cζX|
        ≤ (1 + δ) * Real.sqrt (g₀.inner x cYZ cYZ) *
            Real.sqrt (g₀.inner x cζX cζX) := hbase
      _ = (1 + δ) *
          (Real.sqrt (g₀.inner x cYZ cYZ) * Real.sqrt (g₀.inner x cζX cζX)) := by ring
      _ ≤ (1 + δ) * ((C * G * NY * NZ) * (C * G * Nζ * NX)) := hc
      _ = (1 + δ) * C ^ 2 * G ^ 2 * NX * NY * NZ * Nζ := by ring
  have hT5 : |g₁.inner x cWX ζ| ≤
      (1 + δ) * C ^ 2 * G ^ 2 * NX * NY * NZ * Nζ := by
    have hbase := abs_g1_inner_le_one_add_delta_mul_sqrt_g0
      (I := I) g₀ g₁ T h hδ0 hbound x cWX ζ
    change |g₁.inner x cWX ζ| ≤
      (1 + δ) * Real.sqrt (g₀.inner x cWX cWX) * Nζ at hbase
    have hp := mul_le_mul_of_nonneg_right hcWX hNζ0
    have hc := mul_le_mul_of_nonneg_left hp h1δ0
    calc |g₁.inner x cWX ζ|
        ≤ (1 + δ) * Real.sqrt (g₀.inner x cWX cWX) * Nζ := hbase
      _ = (1 + δ) * (Real.sqrt (g₀.inner x cWX cWX) * Nζ) := by ring
      _ ≤ (1 + δ) * ((C * G * (C * G * NY * NZ) * NX) * Nζ) := hc
      _ = (1 + δ) * C ^ 2 * G ^ 2 * NX * NY * NZ * Nζ := by ring
  exact ⟨hT2, hT5⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_self_of_inner_le
    (g₀ : SmoothRiemannianMetric I M) (x : M) (u : TangentSpace I x) (K : ℝ) (hK : 0 ≤ K)
    (hbd : ∀ z : TangentSpace I x, g₀.inner x u z ≤ K * Real.sqrt (g₀.inner x z z)) :
    Real.sqrt (g₀.inner x u u) ≤ K := by
  have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
  have hself := hbd u
  set Nu : ℝ := Real.sqrt (g₀.inner x u u) with hNu
  have hNu_nn : 0 ≤ Nu := Real.sqrt_nonneg _
  have hNu_sq : Nu * Nu = g₀.inner x u u := by
    rw [hNu, ← Real.sqrt_mul huu_nn, Real.sqrt_mul_self huu_nn]
  rcases eq_or_lt_of_le hNu_nn with h0 | hpos
  · rw [← h0]; exact hK
  · have hle : Nu * Nu ≤ K * Nu := by rw [hNu_sq, hNu]; exact hself
    exact le_of_mul_le_mul_right hle hpos

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sqrt_inner_endoCov_sharpFlatRaiseEndo_apply_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M) (v w : TangentSpace I x),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x
          (((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
            (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x v) w)
          (((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
            (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x v) w)) ≤
        C * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  refine ⟨2 * (1 + δ₀) * C₀, by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x v w
  obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x w
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv_def
  set Nw : ℝ := Real.sqrt (g₀.inner x w w) with hNw_def
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNw_nn : 0 ≤ Nw := Real.sqrt_nonneg _
  set u : TangentSpace I x :=
    ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
      (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x v) w with hu_def
  clear_value G Nv Nw u
  have hbd : ∀ z : TangentSpace I x,
      g₀.inner x u z ≤ (2 * (1 + δ₀) * C₀ * G * Nv * Nw) * Real.sqrt (g₀.inner x z z) := by
    intro z
    set Nz : ℝ := Real.sqrt (g₀.inner x z z) with hNz_def
    have hNz_nn : 0 ≤ Nz := Real.sqrt_nonneg _
    have hform := g0_inner_endoCov_sharpFlatRaise_eq (I := I) (M := M) g₀ g₁ Y x v z
    rw [hYx] at hform
    rw [← hu_def] at hform
    rw [hform]
    set cw : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w v with hcw_def
    set cz : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v with hcz_def
    have hconn_w := hpw g₁ T h hδ hδ0 hbound x w v
    rw [← hG_def, ← hNv_def, ← hNw_def, ← hcw_def] at hconn_w
    have hconn_z := hpw g₁ T h hδ hδ0 hbound x z v
    rw [← hG_def, ← hNv_def, ← hNz_def, ← hcz_def] at hconn_z
    have hδle : (1 : ℝ) + δ ≤ 1 + δ₀ := by linarith only [hδ]
    have h1δ₀_nn : 0 ≤ (1 : ℝ) + δ₀ := by linarith
    have hterm1 : g₁.inner x cw z ≤ (1 + δ₀) * (C₀ * G * Nw * Nv) * Nz := by
      have habs := abs_g1_inner_le_one_add_delta_mul_sqrt_g0
        (I := I) g₀ g₁ T h hδ0 hbound x cw z
      rw [← hNz_def] at habs
      calc g₁.inner x cw z
          ≤ (1 + δ) * Real.sqrt (g₀.inner x cw cw) * Nz :=
            (le_abs_self _).trans habs
        _ ≤ (1 + δ₀) * (C₀ * G * Nw * Nv) * Nz :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hδle hconn_w (Real.sqrt_nonneg _) h1δ₀_nn) hNz_nn
    have hterm2 : g₁.inner x w cz ≤ (1 + δ₀) * (C₀ * G * Nz * Nv) * Nw := by
      have habs := abs_g1_inner_le_one_add_delta_mul_sqrt_g0
        (I := I) g₀ g₁ T h hδ0 hbound x w cz
      rw [← hNw_def] at habs
      calc g₁.inner x w cz
          ≤ (1 + δ) * Nw * Real.sqrt (g₀.inner x cz cz) :=
            (le_abs_self _).trans habs
        _ ≤ (1 + δ₀) * Nw * (C₀ * G * Nz * Nv) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hδle hNw_nn) hconn_z
              (Real.sqrt_nonneg _) (mul_nonneg h1δ₀_nn hNw_nn)
        _ = (1 + δ₀) * (C₀ * G * Nz * Nv) * Nw := by ring
    calc g₁.inner x cw z + g₁.inner x w cz
        ≤ (1 + δ₀) * (C₀ * G * Nw * Nv) * Nz +
            (1 + δ₀) * (C₀ * G * Nz * Nv) * Nw := add_le_add hterm1 hterm2
      _ = (2 * (1 + δ₀) * C₀ * G * Nv * Nw) * Nz := by ring
  have hK_nn : 0 ≤ 2 * (1 + δ₀) * C₀ * G * Nv * Nw :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hC₀0)
        hG_nn) hNv_nn) hNw_nn
  have hres := sqrt_self_of_inner_le (I := I) g₀ x u (2 * (1 + δ₀) * C₀ * G * Nv * Nw) hK_nn hbd
  exact hres

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma abs_unitModel4_iteratedCovGrad_ccTensor02Symm_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M)
    (a b c d : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
    |UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![a, b, c, d]| ≤
      ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d) := by
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  set W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x :=
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)).toSection x with hW_def
  have hunit : UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![a, b, c, d] =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from W)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons a (Fin.cons b (Fin.cons c ![d]))) := by
    rw [UnitModel.unitModel]
    rfl
  rw [hunit]
  have hprim := FibreBounds.abs_tensor04_unit_eval_le_fibreNorm_mul_sqrt (I := I) (M := M) g₀ x W a b c d
  refine le_trans hprim ?_
  have hnorm_le := norm_iteratedCovGrad_two_ccTensor02Symm_le (I := I) (M := M) g₀ T x
  rw [← hW_def] at hnorm_le
  have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
      Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d) := by positivity
  calc ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
        Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
          Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d)
      = ‖(W : DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
          (Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d)) := by ring
    _ ≤ ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
          (Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d)) :=
        mul_le_mul_of_nonneg_right hnorm_le hsqrt_nn
    _ = ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
          Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x b b) *
            Real.sqrt (g₀.inner x c c) * Real.sqrt (g₀.inner x d d) := by ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma half_iteratedCovGrad_ccTensor02Symm_combination_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) (x : M)
    (a b c d : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
    (1 / 2 : ℝ) *
        (UnitModel.unitModel (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T))
            x ![a, b, c, d] +
          UnitModel.unitModel (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T))
            x ![a, c, b, d] -
          UnitModel.unitModel (I := I) (M := M) g₀ 4
            (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T))
            x ![a, d, b, c]) ≤
      (3 / 2 : ℝ) *
        ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ *
          Real.sqrt (g₀.inner x a a) * Real.sqrt (g₀.inner x c c) *
            Real.sqrt (g₀.inner x b b) * Real.sqrt (g₀.inner x d d) := by
  let inst4 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  let r₁ := UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![a, b, c, d]
  let r₂ := UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![a, c, b, d]
  let r₃ := UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![a, d, b, c]
  let G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖
  let Na : ℝ := Real.sqrt (g₀.inner x a a)
  let Nb : ℝ := Real.sqrt (g₀.inner x b b)
  let Nc : ℝ := Real.sqrt (g₀.inner x c c)
  let Nd : ℝ := Real.sqrt (g₀.inner x d d)
  let A : ℝ := G * Na * Nc * Nb * Nd
  have h₁ := abs_unitModel4_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T x a b c d
  have h₂ := abs_unitModel4_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T x a c b d
  have h₃ := abs_unitModel4_iteratedCovGrad_ccTensor02Symm_le (I := I) (M := M) g₀ T x a d b c
  change |r₁| ≤ G * Na * Nb * Nc * Nd at h₁
  change |r₂| ≤ G * Na * Nc * Nb * Nd at h₂
  change |r₃| ≤ G * Na * Nd * Nb * Nc at h₃
  have e₁ : r₁ ≤ A := by
    calc r₁ ≤ |r₁| := le_abs_self r₁
      _ ≤ G * Na * Nb * Nc * Nd := h₁
      _ = A := by dsimp only [A]; ring
  have e₂ : r₂ ≤ A := by
    calc r₂ ≤ |r₂| := le_abs_self r₂
      _ ≤ G * Na * Nc * Nb * Nd := h₂
      _ = A := rfl
  have e₃ : -r₃ ≤ A := by
    calc -r₃ ≤ |r₃| := neg_le_abs r₃
      _ ≤ G * Na * Nd * Nb * Nc := h₃
      _ = A := by dsimp only [A]; ring
  have hsum : r₁ + r₂ + -r₃ ≤ A + A + A := add_le_add (add_le_add e₁ e₂) e₃
  have hscaled := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  change (1 / 2 : ℝ) * (r₁ + r₂ - r₃) ≤ (3 / 2) * G * Na * Nc * Nb * Nd
  calc (1 / 2 : ℝ) * (r₁ + r₂ - r₃)
      = (1 / 2) * (r₁ + r₂ + -r₃) := by rw [sub_eq_add_neg]
    _ ≤ (1 / 2) * (A + A + A) := hscaled
    _ = (3 / 2) * A := by ring
    _ = (3 / 2) * G * Na * Nc * Nb * Nd := by dsimp only [A]; ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sqrt_g0_self_of_g1_inner_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) (u : TangentSpace I x) (K : ℝ) (hK : 0 ≤ K)
    (hbd : ∀ z : TangentSpace I x, g₁.inner x u z ≤ K * Real.sqrt (g₀.inner x z z)) :
    Real.sqrt (g₀.inner x u u) ≤ (1 / (1 - δ)) * K := by
  have hcoeff : 0 < 1 - δ := by linarith
  set Nu : ℝ := Real.sqrt (g₀.inner x u u) with hNu_def
  have hNu_nn : 0 ≤ Nu := Real.sqrt_nonneg _
  have hbd0 : ∀ z : TangentSpace I x,
      g₀.inner x u z ≤ (K + δ * Nu) * Real.sqrt (g₀.inner x z z) := by
    intro z
    set Nz : ℝ := Real.sqrt (g₀.inner x z z) with hNz_def
    have hNz_nn : 0 ≤ Nz := Real.sqrt_nonneg _
    have hg1 := hbd z
    rw [← hNz_def] at hg1
    have hcc : g₀.inner x u z = g₁.inner x u z - ccTensorBilinSymm (I := I) g₀ T x u z := by
      rw [h x u z]; ring
    have hgate := hbound x u z
    have habs : |ccTensorBilinSymm (I := I) g₀ T x u z| ≤ δ * Nu * Nz := by
      rw [hNu_def, hNz_def]; exact hgate
    have hcc_le : - ccTensorBilinSymm (I := I) g₀ T x u z ≤ δ * Nu * Nz := by
      have := (abs_le.mp habs).1
      linarith
    rw [hcc]
    calc g₁.inner x u z - ccTensorBilinSymm (I := I) g₀ T x u z
        ≤ K * Nz + δ * Nu * Nz := by linarith [hg1, hcc_le]
      _ = (K + δ * Nu) * Nz := by ring
  have hKstep : 0 ≤ K + δ * Nu := by positivity
  have hbd' := sqrt_self_of_inner_le (I := I) g₀ x u (K + δ * Nu) hKstep hbd0
  rw [← hNu_def] at hbd'
  have hfinal : (1 - δ) * Nu ≤ K := by linarith [hbd']
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcoeff]
  simpa only [mul_comm] using hfinal

private lemma sq_le_one_add_mul_of_le
    (G Q R : ℝ) (hG_nn : 0 ≤ G) (hR0 : 0 ≤ R)
    (hG_le_R : G ≤ R) (hG_le_Q : G ≤ Q) :
    G ^ 2 ≤ (1 + R) * Q := by
  have hR1_nn : 0 ≤ 1 + R := by linarith
  have hG_le_R1 : G ≤ 1 + R := hG_le_R.trans (by linarith)
  have hmul : G * G ≤ (1 + R) * Q :=
    mul_le_mul hG_le_R1 hG_le_Q hG_nn hR1_nn
  simpa only [pow_two] using hmul

private lemma sq_and_linear_le_one_add_mul
    (G1 G2 Q R : ℝ) (hG1_nn : 0 ≤ G1) (hQ_nn : 0 ≤ Q) (hR0 : 0 ≤ R)
    (hG1_le_R : G1 ≤ R) (hG1_le_Q : G1 ≤ Q) (hG2_le_Q : G2 ≤ Q) :
    G1 ^ 2 ≤ (1 + R) * Q ∧ G2 ≤ (1 + R) * Q := by
  have hsq := sq_le_one_add_mul_of_le G1 Q R hG1_nn hR0 hG1_le_R hG1_le_Q
  have hlinear : G2 ≤ (1 + R) * Q := by
    calc G2 ≤ Q := hG2_le_Q
      _ = 1 * Q := (one_mul Q).symm
      _ ≤ (1 + R) * Q := mul_le_mul_of_nonneg_right (by linarith) hQ_nn
  exact ⟨hsq, hlinear⟩

private lemma product_square_bound
    (A B G u v : ℝ) (hA0 : 0 ≤ A) (hG0 : 0 ≤ G)
    (hu : u ≤ A * G * v) (hv : v ≤ B * G) :
    u ≤ A * B * G ^ 2 := by
  calc u ≤ A * G * v := hu
    _ ≤ A * G * (B * G) := mul_le_mul_of_nonneg_left hv (mul_nonneg hA0 hG0)
    _ = A * B * G ^ 2 := by ring

private lemma perturbation_product_bound
    (δ δ₀ C S u v : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ δ₀)
    (hC0 : 0 ≤ C) (hS0 : 0 ≤ S)
    (hu : u ≤ (1 + δ) * v) (hv : v ≤ C * S) :
    u ≤ (1 + δ₀) * C * S := by
  have h1δ0 : 0 ≤ 1 + δ := by linarith
  calc u ≤ (1 + δ) * v := hu
    _ ≤ (1 + δ) * (C * S) := mul_le_mul_of_nonneg_left hv h1δ0
    _ ≤ (1 + δ₀) * (C * S) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC0 hS0)
    _ = (1 + δ₀) * C * S := by ring

private lemma weighted_sum_le_of_sq_and_linear_bounds
    (G1 G2 Q NX NY NZ Nζ C₀ δ δ₀ R : ℝ)
    (hQ_nn : 0 ≤ Q)
    (hNX_nn : 0 ≤ NX) (hNY_nn : 0 ≤ NY) (hNZ_nn : 0 ≤ NZ) (hNζ_nn : 0 ≤ Nζ)
    (hR1_nn : 0 ≤ 1 + R)
    (hG1sq_le : G1 ^ 2 ≤ (1 + R) * Q) (hG2_le : G2 ≤ (1 + R) * Q)
    (hδ_le : (1 : ℝ) + δ ≤ 1 + δ₀) (hδ_nn : 0 ≤ 1 + δ) :
    (3 / 2 : ℝ) * G2 * NX * NY * NZ * Nζ +
        2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2 * NX * NY * NZ * Nζ ≤
      ((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) * (1 + R) * Q * NX * NY * NZ * Nζ := by
  have hP_nn : 0 ≤ NX * NY * NZ * Nζ := by positivity
  have hRQ_nn : 0 ≤ (1 + R) * Q := mul_nonneg hR1_nn hQ_nn
  have hA : (3 / 2 : ℝ) * G2 * NX * NY * NZ * Nζ ≤
      (3 / 2 : ℝ) * ((1 + R) * Q) * (NX * NY * NZ * Nζ) := by
    have hstep : (3 / 2 : ℝ) * G2 ≤ (3 / 2 : ℝ) * ((1 + R) * Q) :=
      mul_le_mul_of_nonneg_left hG2_le (by norm_num)
    calc (3 / 2 : ℝ) * G2 * NX * NY * NZ * Nζ
        = ((3 / 2 : ℝ) * G2) * (NX * NY * NZ * Nζ) := by ring
      _ ≤ ((3 / 2 : ℝ) * ((1 + R) * Q)) * (NX * NY * NZ * Nζ) :=
          mul_le_mul_of_nonneg_right hstep hP_nn
      _ = (3 / 2 : ℝ) * ((1 + R) * Q) * (NX * NY * NZ * Nζ) := by ring
  have hcoeff_le : 2 * (1 + δ) * C₀ ^ 2 ≤ 2 * (1 + δ₀) * C₀ ^ 2 := by
    have : (1 + δ) * C₀ ^ 2 ≤ (1 + δ₀) * C₀ ^ 2 :=
      mul_le_mul_of_nonneg_right hδ_le (sq_nonneg _)
    linarith
  have hcoeff_nn : (0 : ℝ) ≤ 2 * (1 + δ) * C₀ ^ 2 := by positivity
  have hB : 2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2 * NX * NY * NZ * Nζ ≤
      2 * (1 + δ₀) * C₀ ^ 2 * ((1 + R) * Q) * (NX * NY * NZ * Nζ) := by
    have hstep : 2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2 ≤ 2 * (1 + δ₀) * C₀ ^ 2 * ((1 + R) * Q) := by
      calc 2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2
          ≤ 2 * (1 + δ) * C₀ ^ 2 * ((1 + R) * Q) :=
            mul_le_mul_of_nonneg_left hG1sq_le hcoeff_nn
        _ ≤ 2 * (1 + δ₀) * C₀ ^ 2 * ((1 + R) * Q) :=
            mul_le_mul_of_nonneg_right hcoeff_le hRQ_nn
    calc 2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2 * NX * NY * NZ * Nζ
        = (2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2) * (NX * NY * NZ * Nζ) := by ring
      _ ≤ (2 * (1 + δ₀) * C₀ ^ 2 * ((1 + R) * Q)) * (NX * NY * NZ * Nζ) :=
          mul_le_mul_of_nonneg_right hstep hP_nn
      _ = 2 * (1 + δ₀) * C₀ ^ 2 * ((1 + R) * Q) * (NX * NY * NZ * Nζ) := by ring
  calc (3 / 2 : ℝ) * G2 * NX * NY * NZ * Nζ +
        2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2 * NX * NY * NZ * Nζ
      ≤ (3 / 2 : ℝ) * ((1 + R) * Q) * (NX * NY * NZ * Nζ) +
          2 * (1 + δ₀) * C₀ ^ 2 * ((1 + R) * Q) * (NX * NY * NZ * Nζ) := add_le_add hA hB
    _ = ((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) * (1 + R) * Q * NX * NY * NZ * Nζ := by ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma g1_inner_covDerivConnectionDifference_le_pointwise
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1)
    (C₀ : ℝ) (hC₀0 : 0 ≤ C₀)
    (hconn : ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M) (v w : TangentSpace I x),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        C₀ * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w))
    (g₁ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2)
    (h : ∀ y v w, g₁.inner y v w =
      g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    {δ : ℝ} (hδ : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hjet :
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ≤ R)
    (ζ : TangentSpace I x) :
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
    letI : Bundle.RiemannianBundle
        (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
    g₁.inner x
        (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x) ζ ≤
      (((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) *
          (1 + R) *
          Real.sqrt (‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 +
              ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2) *
          Real.sqrt (g₀.inner x (X x) (X x)) * Real.sqrt (g₀.inner x (Y x) (Y x)) *
          Real.sqrt (g₀.inner x (Z x) (Z x))) * Real.sqrt (g₀.inner x ζ ζ) := by
  classical
  let inst3 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  let inst4 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt hδ hδ₀
  let G1 : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖
  let G2 : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖
  let Q : ℝ := Real.sqrt (G1 ^ 2 + G2 ^ 2)
  let NX : ℝ := Real.sqrt (g₀.inner x (X x) (X x))
  let NY : ℝ := Real.sqrt (g₀.inner x (Y x) (Y x))
  let NZ : ℝ := Real.sqrt (g₀.inner x (Z x) (Z x))
  let Nζ : ℝ := Real.sqrt (g₀.inner x ζ ζ)
  let D : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x
  let ζf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩
  have hζfx : ζf x = ζ := smoothExtensionTangent_eq (I := I) x ζ
  let R41 : ℝ := UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![X x, Z x, Y x, ζ]
  let R42 : ℝ := UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![X x, Y x, Z x, ζ]
  let R43 : ℝ := UnitModel.unitModel (I := I) (M := M) g₀ 4
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 (RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) g₀ T)) x ![X x, ζ, Z x, Y x]
  let cYZ : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)
  let cζX : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x ζ (X x)
  let cWX : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x cYZ (X x)
  let B : ℝ := (1 + δ) * C₀ ^ 2 * G1 ^ 2 * NX * NY * NZ * Nζ
  have hG1_nn : 0 ≤ G1 := norm_nonneg _
  have hG2_nn : 0 ≤ G2 := norm_nonneg _
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hNX_nn : 0 ≤ NX := Real.sqrt_nonneg _
  have hNY_nn : 0 ≤ NY := Real.sqrt_nonneg _
  have hNZ_nn : 0 ≤ NZ := Real.sqrt_nonneg _
  have hNζ_nn : 0 ≤ Nζ := Real.sqrt_nonneg _
  have hG1_le_Q : G1 ≤ Q := by
    calc G1 = Real.sqrt (G1 ^ 2) := (Real.sqrt_sq hG1_nn).symm
      _ ≤ Q := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg G2))
  have hG2_le_Q : G2 ≤ Q := by
    calc G2 = Real.sqrt (G2 ^ 2) := (Real.sqrt_sq hG2_nn).symm
      _ ≤ Q := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg G1))
  have hjet' : G1 ≤ R := hjet
  have hpw : ∀ v w : TangentSpace I x,
      Real.sqrt (g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        C₀ * G1 * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) :=
    fun v w => hconn g₁ T h hδ hδ0 hbound x v w
  have hquad := connectionDifference_quadratic_inner_bounds
    (I := I) g₀ g₁ T h hδ0 hbound C₀ G1 hC₀0 hG1_nn x hpw (X x) (Y x) (Z x) ζ
  change |g₁.inner x cYZ cζX| ≤ B ∧ |g₁.inner x cWX ζ| ≤ B at hquad
  have hrank4 := half_iteratedCovGrad_ccTensor02Symm_combination_le
    (I := I) (M := M) g₀ T x (X x) (Z x) (Y x) ζ
  change (1 / 2 : ℝ) * (R41 + R42 - R43) ≤ (3 / 2 : ℝ) * G2 * NX * NY * NZ * Nζ at hrank4
  have hident := covDerivConnectionDifference_g1inner_eq_half_secondCovGrad_sub_connectionDifferenceSq
    (I := I) (M := M) g₀ g₁ T h X Y Z x ζ
  change g₁.inner x D ζ = (1 / 2 : ℝ) * (R41 + R42 - R43) -
      g₁.inner x cYZ (inverseMetricSharpFib (I := I) g₁ x
        (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ X ζf x)) -
      g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
        (inverseMetricSharpFib (I := I) g₁ x
          (RicciDeTurck.SectionDifference.koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)) ζ at hident
  rw [← RicciDeTurck.SectionDifference.connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ X ζf x,
    ← RicciDeTurck.SectionDifference.connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ Z Y x,
    hζfx] at hident
  change g₁.inner x D ζ = (1 / 2 : ℝ) * (R41 + R42 - R43) -
    g₁.inner x cYZ cζX - g₁.inner x cWX ζ at hident
  change g₁.inner x D ζ ≤
    (((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) * (1 + R) * Q * NX * NY * NZ) * Nζ
  have hB_scaled : 2 * B =
      2 * (1 + δ) * C₀ ^ 2 * G1 ^ 2 * NX * NY * NZ * Nζ := by
    simp only [B, mul_assoc]
  clear_value G1 G2 Q NX NY NZ Nζ D R41 R42 R43 cYZ cζX cWX B
  have hcombine : g₁.inner x D ζ ≤
      (3 / 2 : ℝ) * G2 * NX * NY * NZ * Nζ + 2 * B := by
    rw [hident]
    have hT2le : -g₁.inner x cYZ cζX ≤ B := (neg_le_abs _).trans hquad.1
    have hT5le : -g₁.inner x cWX ζ ≤ B := (neg_le_abs _).trans hquad.2
    calc (1 / 2 : ℝ) * (R41 + R42 - R43) - g₁.inner x cYZ cζX - g₁.inner x cWX ζ
        = ((1 / 2) * (R41 + R42 - R43) + -g₁.inner x cYZ cζX) + -g₁.inner x cWX ζ := by ring
      _ ≤ (((3 / 2) * G2 * NX * NY * NZ * Nζ) + B) + B :=
        add_le_add (add_le_add hrank4 hT2le) hT5le
      _ = (3 / 2) * G2 * NX * NY * NZ * Nζ + 2 * B := by ring
  rw [hB_scaled] at hcombine
  obtain ⟨hG1sq_le, hG2_le⟩ :=
    sq_and_linear_le_one_add_mul G1 G2 Q R hG1_nn hQ_nn hR0 hjet' hG1_le_Q hG2_le_Q
  exact hcombine.trans (weighted_sum_le_of_sq_and_linear_bounds G1 G2 Q NX NY NZ Nζ C₀ δ δ₀ R
    hQ_nn hNX_nn hNY_nn hNZ_nn hNζ_nn (by linarith)
    hG1sq_le hG2_le (by linarith only [hδ, hδ₀]) (by linarith only [hδ0]))

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sqrt_inner_covDerivConnectionDifference_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M)
      (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      {R : ℝ} (_hR0 : 0 ≤ R)
      (_hjet :
        letI : Bundle.RiemannianBundle
            (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
          DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
        ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ≤ R),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
      Real.sqrt (g₀.inner x
          (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x)
          (covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x)) ≤
        C * (1 + R) *
          Real.sqrt (‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 +
              ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2) *
          Real.sqrt (g₀.inner x (X x) (X x)) * Real.sqrt (g₀.inner x (Y x) (Y x)) *
          Real.sqrt (g₀.inner x (Z x) (Z x)) := by
  classical
  let inst3 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  let inst4 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  obtain ⟨C₀, hC₀0, hconn⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  have hceil00 : 0 < 1 - δ₀ := by linarith
  have hCpos : 0 ≤ (1 / (1 - δ₀)) * ((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) := by
    have h1 : 0 ≤ 1 / (1 - δ₀) := one_div_nonneg.mpr (le_of_lt hceil00)
    have h2 : 0 ≤ (3 / 2 : ℝ) + 2 * (1 + δ₀) * C₀ ^ 2 := by positivity
    exact mul_nonneg h1 h2
  refine ⟨(1 / (1 - δ₀)) * ((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2), hCpos, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x X Y Z R hR0 hjet
  have hceil0 : 0 < 1 - δ₀ := by linarith
  have hδ_lt1 : δ < 1 := by linarith
  have hcoeff : 0 < 1 - δ := by linarith
  set Q : ℝ := Real.sqrt (‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 +
      ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2) with hQ_def
  set NX : ℝ := Real.sqrt (g₀.inner x (X x) (X x)) with hNX_def
  set NY : ℝ := Real.sqrt (g₀.inner x (Y x) (Y x)) with hNY_def
  set NZ : ℝ := Real.sqrt (g₀.inner x (Z x) (Z x)) with hNZ_def
  set D : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x with hD_def
  set Kc : ℝ := ((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) * (1 + R) * Q * NX * NY * NZ with hKc_def
  have hQ_nn : 0 ≤ Q := by rw [hQ_def]; exact Real.sqrt_nonneg _
  have hNX_nn : 0 ≤ NX := by rw [hNX_def]; exact Real.sqrt_nonneg _
  have hNY_nn : 0 ≤ NY := by rw [hNY_def]; exact Real.sqrt_nonneg _
  have hNZ_nn : 0 ≤ NZ := by rw [hNZ_def]; exact Real.sqrt_nonneg _
  have hKc_nn : 0 ≤ Kc := by
    rw [hKc_def]
    have hcoeff_nn : 0 ≤ (3 / 2 : ℝ) + 2 * (1 + δ₀) * C₀ ^ 2 := by positivity
    have hR1_nn : 0 ≤ 1 + R := by linarith
    have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg hcoeff_nn hR1_nn) hQ_nn) hNX_nn) hNY_nn) hNZ_nn
    exact this
  have hbd : ∀ ζ : TangentSpace I x, g₁.inner x D ζ ≤ Kc * Real.sqrt (g₀.inner x ζ ζ) := by
    intro ζ
    have hpw := g1_inner_covDerivConnectionDifference_le_pointwise (I := I) (M := M) g₀ hδ₀ C₀ hC₀0 hconn
      g₁ T h hδ hδ0 hbound x X Y Z hR0 hjet ζ
    rw [← hD_def, ← hQ_def, ← hNX_def, ← hNY_def, ← hNZ_def, ← hKc_def] at hpw
    exact hpw
  have hsqrt := sqrt_g0_self_of_g1_inner_le (I := I) g₀ g₁ T h hδ0 hδ_lt1 hbound x D Kc hKc_nn hbd
  refine le_trans hsqrt ?_
  have hconv : (1 / (1 - δ)) ≤ (1 / (1 - δ₀)) := by
    rw [div_le_div_iff₀ hcoeff hceil0]; linarith
  calc (1 / (1 - δ)) * Kc
      ≤ (1 / (1 - δ₀)) * Kc := mul_le_mul_of_nonneg_right hconv hKc_nn
    _ = (1 / (1 - δ₀)) * ((3 / 2) + 2 * (1 + δ₀) * C₀ ^ 2) * (1 + R) * Q * NX * NY * NZ := by
        rw [hKc_def]; ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sqrt_inner_covDerivRaisedKoszul_endoTerm_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M)
      (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (_hX : g₀.inner x (X x) (X x) = 1) (_hY : g₀.inner x (Y x) (Y x) = 1)
      (_hZ : g₀.inner x (Z x) (Z x) = 1),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x
          (((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
              (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)))
          (((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
              (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x)))) ≤
        C * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let inst3 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨Cendo, hCendo0, hendo⟩ :=
    sqrt_inner_endoCov_sharpFlatRaiseEndo_apply_le (I := I) (M := M) g₀ hδ₀0 hδ₀
  obtain ⟨Cconn, hCconn0, hconn⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  refine ⟨Cendo * Cconn, mul_nonneg hCendo0 hCconn0, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x X Y Z hX hY hZ
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG0 : 0 ≤ G := norm_nonneg _
  set D : TangentSpace I x :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x) with hD_def
  set A : TangentSpace I x :=
    ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
      (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x)) D with hA_def
  have hAbound := hendo g₁ T h hδ hδ0 hbound x (X x) D
  rw [← hA_def, ← hG_def, hX, Real.sqrt_one, mul_one] at hAbound
  have hDbound := hconn g₁ T h hδ hδ0 hbound x (Y x) (Z x)
  rw [← hD_def, ← hG_def, hY, hZ, Real.sqrt_one, mul_one, mul_one] at hDbound
  change Real.sqrt (g₀.inner x A A) ≤ Cendo * Cconn * G ^ 2
  exact product_square_bound Cendo Cconn G _ _ hCendo0 hG0 hAbound hDbound

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sqrt_inner_covDerivRaisedKoszulVec_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ Carm : ℝ, 0 ≤ Carm ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M)
      (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
      (_hX : g₀.inner x (X x) (X x) = 1) (_hY : g₀.inner x (Y x) (Y x) = 1)
      (_hZ : g₀.inner x (Z x) (Z x) = 1)
      {R : ℝ} (_hR0 : 0 ≤ R)
      (_hjet :
        letI : Bundle.RiemannianBundle
            (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
          DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
        ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ≤ R),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
      Real.sqrt (g₀.inner x
          (covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x)
          (covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x)) ≤
        Carm * (1 + R) *
          Real.sqrt (‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 +
              ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2) := by
  classical
  let inst3 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  let inst4 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  obtain ⟨Carm, hCarm0, harm⟩ :=
    sqrt_inner_covDerivRaisedKoszul_endoTerm_le (I := I) (M := M) g₀ hδ₀0 hδ₀
  obtain ⟨Ccdc, hCcdc0, hcdc⟩ :=
    sqrt_inner_covDerivConnectionDifference_le (I := I) (M := M) g₀ hδ₀0 hδ₀
  refine ⟨Carm + (1 + δ₀) * Ccdc, by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x X Y Z hX hY hZ R hR0 hjet
  let G1 : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖
  let G2 : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖
  let Q : ℝ := Real.sqrt (G1 ^ 2 + G2 ^ 2)
  let A : TangentSpace I x :=
    ((OperatorField.Calculus.SlotInsertion.endoCovariantDerivative (I := I) (M := M) g₀)
        (sharpFlatRaiseEndoField (I := I) (M := M) g₀ g₁) x (X x))
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Y x) (Z x))
  let D : TangentSpace I x :=
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x
  let B : TangentSpace I x := sharpFlatRaiseEndo (I := I) g₀ g₁ x D
  let NA : ℝ := Real.sqrt (g₀.inner x A A)
  let NB : ℝ := Real.sqrt (g₀.inner x B B)
  have hG1_nn : 0 ≤ G1 := norm_nonneg _
  have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
  have hG1_le_Q : G1 ≤ Q := by
    calc G1 = Real.sqrt (G1 ^ 2) := (Real.sqrt_sq hG1_nn).symm
      _ ≤ Q := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg G2))
  have hjet' : G1 ≤ R := hjet
  have hR1_nn : 0 ≤ 1 + R := by linarith
  have hNA_le : NA ≤ Carm * G1 ^ 2 := harm g₁ T h hδ hδ0 hbound x X Y Z hX hY hZ
  have hneumann : NB ≤ (1 + δ) * Real.sqrt (g₀.inner x D D) :=
    sqrt_inner_sharpFlatRaiseEndo_le (I := I) g₀ g₁ T h hδ0 hbound x D
  have hDbound := hcdc g₁ T h hδ hδ0 hbound x X Y Z hR0 hjet
  rw [hX, hY, hZ, Real.sqrt_one, mul_one, mul_one, mul_one] at hDbound
  change Real.sqrt (g₀.inner x D D) ≤ Ccdc * (1 + R) * Q at hDbound
  have hDbound' : Real.sqrt (g₀.inner x D D) ≤ Ccdc * ((1 + R) * Q) := by
    simpa only [mul_assoc] using hDbound
  have hNB_le : NB ≤ (1 + δ₀) * Ccdc * ((1 + R) * Q) :=
    perturbation_product_bound δ δ₀ Ccdc ((1 + R) * Q) NB
      (Real.sqrt (g₀.inner x D D)) hδ0 hδ hCcdc0 (mul_nonneg hR1_nn hQ_nn) hneumann hDbound'
  have htri : Real.sqrt (g₀.inner x (A + B) (A + B)) ≤ NA + NB :=
    SmoothRiemannianMetric.gNorm_add_le (I := I) (M := M) g₀ x A B
  have hsplit : covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x = A + B :=
    covDerivRaisedKoszulVec_eq_endoCov_add_sharpFlat (I := I) (M := M) g₀ g₁ X Y Z x
  change Real.sqrt (g₀.inner x
      (covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x)
      (covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x)) ≤
    (Carm + (1 + δ₀) * Ccdc) * (1 + R) * Q
  rw [hsplit]
  clear_value G1 G2 Q A D B NA NB
  refine htri.trans ?_
  have hG1sq_le := sq_le_one_add_mul_of_le G1 Q R hG1_nn hR0 hjet' hG1_le_Q
  calc NA + NB
      ≤ Carm * G1 ^ 2 + (1 + δ₀) * Ccdc * ((1 + R) * Q) := add_le_add hNA_le hNB_le
    _ ≤ Carm * ((1 + R) * Q) + (1 + δ₀) * Ccdc * ((1 + R) * Q) :=
        add_le_add (mul_le_mul_of_nonneg_left hG1sq_le hCarm0) (le_refl _)
    _ = (Carm + (1 + δ₀) * Ccdc) * (1 + R) * Q := by ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_one_raisedKoszul_le_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M) {R : ℝ} (_hR0 : 0 ≤ R)
      (_hjet :
        letI : Bundle.RiemannianBundle
            (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
          DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
        ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ≤ R),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + 1) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 1 (raisedKoszul (I := I) g₀ g₁)).toSection x) ≤
        C ^ 2 * (1 + R) ^ 2 *
          (‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
                DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 +
            ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
              DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ ^ 2) := by
  classical
  let inst3 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  let inst4 : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 4
  obtain ⟨Carm, hCarm0, harm⟩ :=
    sqrt_inner_covDerivRaisedKoszulVec_le (I := I) (M := M) g₀ hδ₀0 hδ₀
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 4) * Carm, by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x R hR0 hjet
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  set G1 : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG1_def
  set G2 : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 4 I x)‖ with hG2_def
  have hG1_nn : 0 ≤ G1 := norm_nonneg _
  have hG2_nn : 0 ≤ G2 := norm_nonneg _
  have hjet' : G1 ≤ R := hjet
  have hQ_nn : (0 : ℝ) ≤ G1 ^ 2 + G2 ^ 2 :=
    add_nonneg (sq_nonneg G1) (sq_nonneg G2)
  have hiter1 : CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 1 (raisedKoszul (I := I) g₀ g₁) =
      CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) := by
    rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
  rw [hiter1]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 3 x
    ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x)
    e bse hnE hbse horth]
  have hR1_nn : 0 ≤ 1 + R := by linarith
  have heach : ∀ (K : Fin 1 → Fin n) (J : Fin 3 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 3
        ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x) n e K J) ^ 2
          ≤
        (Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2) := by
    intro K J
    obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x (e (J 0))
    obtain ⟨Y, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x (e (J 1))
    obtain ⟨Z, hZx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x (e (J 2))
    rw [fiberNormSqComponent_covGrad_raisedKoszul (I := I) (M := M) g₀ g₁ x e K J X Y Z hXx hYx hZx]
    set u : TangentSpace I x := covDerivRaisedKoszulVec (I := I) g₀ g₁ X Y Z x with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    rw [hKK, one_mul] at hcs
    have hXX : g₀.inner x (X x) (X x) = 1 := by rw [hXx, horth (J 0) (J 0)]; simp
    have hYY : g₀.inner x (Y x) (Y x) = 1 := by rw [hYx, horth (J 1) (J 1)]; simp
    have hZZ : g₀.inner x (Z x) (Z x) = 1 := by rw [hZx, horth (J 2) (J 2)]; simp
    have hroot := harm g₁ T h hδ hδ0 hbound x X Y Z hXX hYY hZZ hR0 hjet
    rw [← hu_def, ← hG1_def, ← hG2_def] at hroot
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u := Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have hsqrtQ_sq : Real.sqrt (G1 ^ 2 + G2 ^ 2) ^ 2 = G1 ^ 2 + G2 ^ 2 :=
      Real.sq_sqrt hQ_nn
    have huu_le : g₀.inner x u u ≤ (Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2) := by
      rw [← hsqrt_eq]
      have hmul := mul_self_le_mul_self hsqrt_nn hroot
      have hexpand : (Carm * (1 + R) * Real.sqrt (G1 ^ 2 + G2 ^ 2)) *
          (Carm * (1 + R) * Real.sqrt (G1 ^ 2 + G2 ^ 2)) =
          (Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2) := by
        rw [show (Carm * (1 + R) * Real.sqrt (G1 ^ 2 + G2 ^ 2)) *
              (Carm * (1 + R) * Real.sqrt (G1 ^ 2 + G2 ^ 2)) =
            (Carm * (1 + R)) ^ 2 *
              (Real.sqrt (G1 ^ 2 + G2 ^ 2) * Real.sqrt (G1 ^ 2 + G2 ^ 2)) from by ring]
        rw [show Real.sqrt (G1 ^ 2 + G2 ^ 2) * Real.sqrt (G1 ^ 2 + G2 ^ 2) =
            Real.sqrt (G1 ^ 2 + G2 ^ 2) ^ 2 from by ring, hsqrtQ_sq]
      rw [hexpand] at hmul
      simpa only [pow_two] using hmul
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2) := huu_le
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 3 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 3
          ((CovariantGradient.covGrad (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁)).toSection x) n e K J) ^
            2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 3 → Fin n,
          (Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2) :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 3 → Fin n) : ℝ) *
        ((Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2)) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 4) * Carm) ^ 2 * (1 + R) ^ 2 *
          (G1 ^ 2 + G2 ^ 2) := by
        have hcard : (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 3 → Fin n) : ℝ)
            = (n : ℝ) ^ 4 := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin]
          push_cast
          ring
        rw [hcard, ← hnE]
        have hsq : Real.sqrt ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ 4 :=
          Real.sq_sqrt (by positivity)
        rw [show (Real.sqrt ((n : ℝ) ^ 4) * Carm) ^ 2 * (1 + R) ^ 2 * (G1 ^ 2 + G2 ^ 2)
            = Real.sqrt ((n : ℝ) ^ 4) ^ 2 *
                ((Carm * (1 + R)) ^ 2 * (G1 ^ 2 + G2 ^ 2)) from by ring]
        rw [hsq]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_flatTermCc
    (g₀ g₁ : SmoothRiemannianMetric I M) (kind : Bool) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        ((flatTermCc (I := I) g₀ g₁ kind).toSection x) n e K J =
      g₀.inner x
        (flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) (e (J 0)))
        (e (J 1)) := by
  rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        ((flatTermCc (I := I) g₀ g₁ kind).toSection x) n e K J =
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (flatTermCc (I := I) g₀ g₁ kind).toSection x)
        (coframeS (I := I) (M := M) g₀ x 1 e K))
        (fun k => e (J k)) from rfl]
  rw [FunctionalAnalysis.TensorField.coframeS_one_eq_g0FlatCLM (I := I) (M := M) g₀ x e K]
  rw [flatTermCc_toSection]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        flatTermFib (I := I) g₀ g₁ kind x) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0)))
      = flatTermPairing (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) from rfl]
  rw [show (flatTermPairing (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))))
        (fun k => e (J k))
      = g₀.inner x
          (flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) (e (J 0)))
          (e (J 1)) from flatTermPairing_apply (I := I) g₀ g₁ kind x _ _]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sqrt_inner_flatTermVec_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ Carm : ℝ, 0 ≤ Carm ∧ ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (kind : Bool) (x : M) (v0 w : TangentSpace I x)
      (_hw : g₀.inner x w w = 1),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x
          (flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) v0)
          (flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) v0)) ≤
        Carm *
          ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
              DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v0 v0) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  refine ⟨(1 / (1 - δ₀)) ^ 2 * C₀, by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound kind x v0 w hw
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  have hceil0 : 0 < 1 - δ₀ := by linarith
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  set Nv0 : ℝ := Real.sqrt (g₀.inner x v0 v0) with hNv0_def
  have hNv0_nn : 0 ≤ Nv0 := Real.sqrt_nonneg _
  set s : TangentSpace I x :=
    inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) with hs_def
  have hs_sqrt : Real.sqrt (g₀.inner x s s) ≤ (1 / (1 - δ₀)) := by
    have hsfib := norm_inverseMetricSharpFib_g0Flat_le
      (I := I) g₀ g₁ (ccTensorBilinSymm (I := I) g₀ T) hg₁
      (by linarith : δ < 1) hδ0 hbound x w
    rw [hw, Real.sqrt_one, mul_one] at hsfib
    rw [← hs_def] at hsfib
    have hinv_le : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
      have hcoeff : 0 < 1 - δ := by linarith
      rw [div_le_div_iff₀ hcoeff hceil0]; linarith
    exact le_trans hsfib hinv_le
  have hge1 : (1 : ℝ) ≤ 1 / (1 - δ₀) := by
    rw [le_div_iff₀ hceil0]; linarith
  clear_value G Nv0 s
  have hbound_target : Real.sqrt (g₀.inner x
      (flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) v0)
      (flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) v0)) ≤
      C₀ * G * (1 / (1 - δ₀)) ^ 2 * Nv0 := by
    cases kind with
    | true =>
        have hval : flatTermVec (I := I) g₀ g₁ true x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) v0 =
            - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x s v0 := by
          rw [flatTermVec, ite_eq_left rfl, hs_def]
        rw [hval]
        rw [show g₀.inner x (- DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x s v0)
              (- DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x s v0) =
            g₀.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x s v0)
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x s v0) from by
          simp only [map_neg, neg_apply, neg_neg]]
        have hconn := hpw g₁ T h hδ hδ0 hbound x s v0
        rw [← hG_def, ← hNv0_def] at hconn
        refine hconn.trans ?_
        have hss_sqrt_le : Real.sqrt (g₀.inner x s s) ≤ (1 / (1 - δ₀)) ^ 2 := by
          have hsq_ge : 1 / (1 - δ₀) ≤ (1 / (1 - δ₀)) ^ 2 := by
            simpa only [mul_one, pow_two] using
              mul_le_mul_of_nonneg_left hge1 (le_trans (by norm_num) hge1)
          exact le_trans hs_sqrt hsq_ge
        have hC₀G_nn : 0 ≤ C₀ * G := mul_nonneg hC₀0 hG_nn
        calc C₀ * G * Real.sqrt (g₀.inner x s s) * Nv0
            ≤ C₀ * G * ((1 / (1 - δ₀)) ^ 2) * Nv0 := by
              refine mul_le_mul_of_nonneg_right ?_ hNv0_nn
              exact mul_le_mul_of_nonneg_left hss_sqrt_le hC₀G_nn
    | false =>
        set Dfun : TangentSpace I x →L[ℝ] ℝ :=
          (-(DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToCLM (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w)).comp
              ((DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x).flip v0)) with hDfun_def
        have hval : flatTermVec (I := I) g₀ g₁ false x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w) v0 =
            inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) Dfun.toLinearMap) := by
          rw [flatTermVec, ite_eq_right (by decide : ¬ (false = true)), hDfun_def]
        rw [hval]
        have hKnn : 0 ≤ C₀ * G * Nv0 := mul_nonneg (mul_nonneg hC₀0 hG_nn) hNv0_nn
        have hdual : ∀ z : TangentSpace I x,
            g₁.inner x
                (inverseMetricSharpFib (I := I) g₁ x
                  (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) Dfun.toLinearMap)) z ≤
              (C₀ * G * Nv0) * Real.sqrt (g₀.inner x z z) := by
          intro z
          rw [inverseMetricSharpFib_inner, DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
            DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_dualToCotangent]
          change Dfun z ≤ _
          have hDval : Dfun z =
              - g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0) := by
            rw [hDfun_def, neg_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.flip_apply]
            change - DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x w)
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0) = _
            rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
          rw [hDval]
          have hcs := abs_metric_inner_le_sqrt_metric_quadratic (I := I) (M := M) g₀ x w
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0)
          rw [hw, Real.sqrt_one, one_mul] at hcs
          have hconn := hpw g₁ T h hδ hδ0 hbound x z v0
          rw [← hG_def, ← hNv0_def] at hconn
          calc -g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0)
              ≤ |g₀.inner x w (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0)| :=
                neg_le_abs _
            _ ≤ Real.sqrt (g₀.inner x
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0)
                (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x z v0)) := hcs
            _ ≤ C₀ * G * Real.sqrt (g₀.inner x z z) * Nv0 := hconn
            _ = (C₀ * G * Nv0) * Real.sqrt (g₀.inner x z z) := by ring
        have hnorm := sqrt_g0_self_of_g1_inner_le (I := I) g₀ g₁ T h hδ0
          (lt_of_le_of_lt hδ hδ₀) hbound x
          (inverseMetricSharpFib (I := I) g₁ x (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) Dfun.toLinearMap))
          (C₀ * G * Nv0) hKnn hdual
        have hinv_le : 1 / (1 - δ) ≤ (1 / (1 - δ₀)) ^ 2 := by
          have hcoeff : 0 < 1 - δ := by linarith
          have hle : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
            rw [div_le_div_iff₀ hcoeff hceil0]
            linarith
          refine hle.trans ?_
          simpa only [mul_one, pow_two] using
            mul_le_mul_of_nonneg_left hge1 (le_trans (by norm_num) hge1)
        calc _ ≤ (1 / (1 - δ)) * (C₀ * G * Nv0) := hnorm
          _ ≤ (1 / (1 - δ₀)) ^ 2 * (C₀ * G * Nv0) :=
            mul_le_mul_of_nonneg_right hinv_le hKnn
          _ = C₀ * G * (1 / (1 - δ₀)) ^ 2 * Nv0 := by ring
  refine hbound_target.trans ?_
  apply le_of_eq; ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_flatTermCc_le_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) (kind : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((flatTermCc (I := I) g₀ g₁ kind).toSection x) ≤
        C ^ 2 * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨Carm, hCarm0, harm⟩ :=
    sqrt_inner_flatTermVec_le (I := I) (M := M) g₀ hδ₀0 hδ₀
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * Carm, by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 2 x
    ((flatTermCc (I := I) g₀ g₁ kind).toSection x) e bse hnE hbse horth]
  have heach : ∀ (K : Fin 1 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        ((flatTermCc (I := I) g₀ g₁ kind).toSection x) n e K J) ^ 2 ≤
        Carm ^ 2 * G ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_flatTermCc (I := I) g₀ g₁ kind x e K J]
    set u : TangentSpace I x :=
      flatTermVec (I := I) g₀ g₁ kind x (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (e (K 0))) (e (J 0))
      with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x u (e (J 1))
    have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
    rw [hJ1, mul_one] at hcs
    have hKK : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by rw [horth (K 0) (K 0)]; simp
    have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    have hroot := harm g₁ T h hδ hδ0 hbound kind x (e (J 0)) (e (K 0)) hKK
    rw [← hu_def, hJ0, Real.sqrt_one, mul_one, ← hG_def] at hroot
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u := Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have hrhs_nn : 0 ≤ Carm * G := mul_nonneg hCarm0 hG_nn
    have huu_le : g₀.inner x u u ≤ (Carm * G) ^ 2 := by
      rw [← hsqrt_eq]
      have := mul_self_le_mul_self hsqrt_nn hroot
      nlinarith [this, hroot, hrhs_nn]
    calc (g₀.inner x u (e (J 1))) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (Carm * G) ^ 2 := huu_le
      _ = Carm ^ 2 * G ^ 2 := by ring
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
          ((flatTermCc (I := I) g₀ g₁ kind).toSection x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n, Carm ^ 2 * G ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ) *
        (Carm ^ 2 * G ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * Carm) ^ 2 * G ^ 2 := by
        have hcard : (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ)
            = (n : ℝ) ^ 3 := by
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_fin]
          push_cast
          ring
        rw [hcard, ← hnE]
        have hsq : Real.sqrt ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 3 :=
          Real.sq_sqrt (by positivity)
        rw [show (Real.sqrt ((n : ℝ) ^ 3) * Carm) ^ 2 * G ^ 2
            = Real.sqrt ((n : ℝ) ^ 3) ^ 2 * (Carm ^ 2 * G ^ 2) from by ring]
        rw [hsq]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_one_sharpFlatEndoCc_le_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + 1) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 1 (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
        C ^ 2 * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨Ctrue, hCtrue0, harmTrue⟩ :=
    riemannianFiberNormSq_flatTermCc_le_of_lt_one (I := I) (M := M) g₀ hδ₀0 hδ₀ true
  obtain ⟨Cfalse, hCfalse0, harmFalse⟩ :=
    riemannianFiberNormSq_flatTermCc_le_of_lt_one (I := I) (M := M) g₀ hδ₀0 hδ₀ false
  refine ⟨Real.sqrt (2 * Ctrue ^ 2 + 2 * Cfalse ^ 2), by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  have harms := riemannianFiberNormSq_iteratedCovGrad_sharpFlatEndoCc_succ_le_terms (I := I) (M := M)
    g₀ g₁ 0 x
  rw [CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_zero] at harms
  have hbtrue := harmTrue g₁ T h hδ hδ0 hbound x
  have hbfalse := harmFalse g₁ T h hδ hδ0 hbound x
  rw [← hG_def] at hbtrue hbfalse
  refine harms.trans ?_
  have hcombine : 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((1 + 1) + 0) x
        ((flatTermCc (I := I) g₀ g₁ true).toSection x) +
      2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((1 + 1) + 0) x
        ((flatTermCc (I := I) g₀ g₁ false).toSection x) ≤
      2 * (Ctrue ^ 2 * G ^ 2) + 2 * (Cfalse ^ 2 * G ^ 2) := by
    have hbtrue' : riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((1 + 1) + 0) x
        ((flatTermCc (I := I) g₀ g₁ true).toSection x) ≤ Ctrue ^ 2 * G ^ 2 := hbtrue
    have hbfalse' : riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((1 + 1) + 0) x
        ((flatTermCc (I := I) g₀ g₁ false).toSection x) ≤ Cfalse ^ 2 * G ^ 2 := hbfalse
    linarith [hbtrue', hbfalse']
  refine hcombine.trans ?_
  have hCsq : Real.sqrt (2 * Ctrue ^ 2 + 2 * Cfalse ^ 2) ^ 2 = 2 * Ctrue ^ 2 + 2 * Cfalse ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [hCsq]
  ring_nf
  rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference

end
