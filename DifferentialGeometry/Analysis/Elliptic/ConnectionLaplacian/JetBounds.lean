module

public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.HomFieldJetDecomposition
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem iteratedCovGrad_connectionLaplacian_commutator_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∀ p, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + m + p) x
            ((iteratedCovGrad (I := I) g 0 (s + m) p
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m)
                  (iteratedCovGrad (I := I) g 0 s m T) -
                iteratedCovGrad (I := I) g 0 s m
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T))).toSection x) ≤
          C * ∑ a ∈ Finset.range (m + p + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
              ((iteratedCovGrad (I := I) g 0 s a T).toSection x) := by
  revert s
  induction m with
  | zero =>
    intro s p
    refine ⟨0, le_refl 0, fun T x => ?_⟩
    have hcomm0 :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + 0) (iteratedCovGrad (I := I) g 0 s 0 T) -
            iteratedCovGrad (I := I) g 0 s 0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T) =
          (0 : SmoothCcTensor g 0 (s + 0)) := by
      simp only [iteratedCovGrad_zero, Nat.add_zero, sub_self]
    rw [hcomm0]
    have hz : iteratedCovGrad (I := I) g 0 (s + 0) p (0 : SmoothCcTensor g 0 (s + 0)) =
        (0 : SmoothCcTensor g 0 (s + 0 + p)) := by
      have := iteratedCovGrad_sub (I := I) (M := M) g 0 (s + 0) p
        (0 : SmoothCcTensor g 0 (s + 0)) (0 : SmoothCcTensor g 0 (s + 0))
      simpa using this
    rw [hz]
    have hzero : ((0 : SmoothCcTensor g 0 (s + 0 + p)).toSection x :
        TensorRSSpace 0 ((s + 0) + p) I x) = 0 := rfl
    rw [show ((0 : SmoothCcTensor g 0 (s + 0 + p)).toSection x) =
        (0 : TensorRSSpace 0 ((s + 0) + p) I x) from hzero]
    rw [riemannianFiberNormSq_zero (I := I) (M := M) g 0 ((s + 0) + p) x]
    exact mul_nonneg (le_refl 0)
      (Finset.sum_nonneg (fun a _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + a) x
        _))
  | succ m ih =>
    intro s p
    obtain ⟨Cm, hCm_nn, hCm⟩ := ih s (p + 1)
    obtain ⟨K, hK_nn, hK⟩ :=
      iteratedCovGrad_pointwiseTensorCurv_fiberNormSq_le (I := I) (M := M) g (s + m) p
    refine ⟨2 * K + 2 * Cm, by positivity, fun T x => ?_⟩
    have hsplit :
        DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + (m + 1))
              (iteratedCovGrad (I := I) g 0 s (m + 1) T) -
            iteratedCovGrad (I := I) g 0 s (m + 1)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T) =
          pointwiseTensorCurv (I := I) (M := M) g (s + m)
              (iteratedCovGrad (I := I) g 0 s m T) +
            covGrad (I := I) (M := M) g 0 (s + m)
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m)
                  (iteratedCovGrad (I := I) g 0 s m T) -
                iteratedCovGrad (I := I) g 0 s m
                  (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T)) := by
      rw [iteratedCovGrad_succ (I := I) (M := M) g 0 s m T,
        iteratedCovGrad_succ (I := I) (M := M) g 0 s m
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T)]
      change DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m + 1)
            (covGrad (I := I) (M := M) g 0 (s + m) (iteratedCovGrad (I := I) g 0 s m T)) -
          covGrad (I := I) (M := M) g 0 (s + m)
            (iteratedCovGrad (I := I) g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T)) =
        pointwiseTensorCurv (I := I) (M := M) g (s + m) (iteratedCovGrad (I := I) g 0 s m T) +
          covGrad (I := I) (M := M) g 0 (s + m)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad (I := I) g 0 s m T) -
              iteratedCovGrad (I := I) g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T))
      rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g (s + m)
          (iteratedCovGrad (I := I) g 0 s m T),
        covGrad_sub (I := I) (M := M) g 0 (s + m)]
      abel
    set comm_m : SmoothCcTensor g 0 (s + m) :=
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad (I := I) g 0 s m T) -
        iteratedCovGrad (I := I) g 0 s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T) with hcomm_m
    set gradm : SmoothCcTensor g 0 (s + m) := iteratedCovGrad (I := I) g 0 s m T with hgradm
    set fullSum : ℝ := ∑ a ∈ Finset.range (m + 1 + p + 1),
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
        ((iteratedCovGrad (I := I) g 0 s a T).toSection x) with hfullSum
    have hfullSum_nn : 0 ≤ fullSum :=
      Finset.sum_nonneg (fun a _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + a) x _)
    have happ :
        (iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 (s + (m + 1))
                (iteratedCovGrad (I := I) g 0 s (m + 1) T) -
              iteratedCovGrad (I := I) g 0 s (m + 1)
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T))).toSection x =
          (iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
              (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)).toSection x +
            (iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
              (covGrad (I := I) (M := M) g 0 (s + m) comm_m)).toSection x := by
      rw [hsplit, iteratedCovGrad_add (I := I) (M := M) g 0 (s + (m + 1)) p,
        SmoothCcTensor.toSection_add]
      rfl
    rw [happ]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g 0 ((s + (m + 1)) + p) x
      ((iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
        (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)).toSection x)
      ((iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
        (covGrad (I := I) (M := M) g 0 (s + m) comm_m)).toSection x)) ?_
    have harm1 :
        riemannianFiberNormSq (I := I) (M := M) g 0 ((s + (m + 1)) + p) x
            ((iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
              (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)).toSection x) ≤
          K * fullSum := by
      have hKb := hK gradm x
      have hreindex : ∀ a,
          riemannianFiberNormSq (I := I) (M := M) g 0 ((s + m) + a) x
              ((iteratedCovGrad (I := I) g 0 (s + m) a gradm).toSection x) =
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + (m + a)) x
              ((iteratedCovGrad (I := I) g 0 s (m + a) T).toSection x) := by
        intro a
        rw [hgradm]
        exact Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 s m a T x
      rw [Finset.sum_congr rfl (fun a _ => hreindex a)] at hKb
      refine hKb.trans ?_
      have hIco : ∑ a ∈ Finset.range (p + 2),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + (m + a)) x
              ((iteratedCovGrad (I := I) g 0 s (m + a) T).toSection x) =
          ∑ b ∈ Finset.Ico m (m + (p + 2)),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + b) x
              ((iteratedCovGrad (I := I) g 0 s b T).toSection x) := by
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr (by congr 1; omega) (fun a _ => by rw [show m + a = m + a from rfl])
      rw [hfullSum, hIco]
      refine mul_le_mul_of_nonneg_left ?_ (hK_nn)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + b) x _)
      intro b hb
      rw [Finset.mem_Ico] at hb
      rw [Finset.mem_range]
      omega
    have harm2 :
        riemannianFiberNormSq (I := I) (M := M) g 0 ((s + (m + 1)) + p) x
            ((iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
              (covGrad (I := I) (M := M) g 0 (s + m) comm_m)).toSection x) ≤
          Cm * fullSum := by
      have hCmb := hCm T x
      rw [← hcomm_m] at hCmb
      have hsum_eq : ∑ a ∈ Finset.range (m + (p + 1) + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
              ((iteratedCovGrad (I := I) g 0 s a T).toSection x) = fullSum := by
        rw [hfullSum, show m + (p + 1) + 1 = m + 1 + p + 1 from by omega]
      rw [hsum_eq] at hCmb
      have h := Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 (s + m) 1 p comm_m
        x
      rw [iteratedCovGrad_succ (I := I) (M := M) g 0 (s + m) 0 comm_m,
        iteratedCovGrad_zero] at h
      rw [Nat.add_comm 1 p] at h
      exact h.trans_le hCmb
    calc 2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + (m + 1)) + p) x
              ((iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
                (pointwiseTensorCurv (I := I) (M := M) g (s + m) gradm)).toSection x) +
            2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + (m + 1)) + p) x
              ((iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
                (covGrad (I := I) (M := M) g 0 (s + m) comm_m)).toSection x)
        ≤ 2 * (K * fullSum) + 2 * (Cm * fullSum) :=
          add_le_add (mul_le_mul_of_nonneg_left harm1 (by norm_num))
            (mul_le_mul_of_nonneg_left harm2 (by norm_num))
      _ = (2 * K + 2 * Cm) * fullSum := by ring

end Elliptic
end Analysis
end DifferentialGeometry

end

section JetTowerSource

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic.ConnectionLaplacian

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section BalLadder

omit [CompactSpace M] [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma iteratedCovGrad_norm_comp (g : SmoothRiemannianMetric I M) (r s j i : ℕ)
    (Ψ : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r (s + j) i (iteratedCovGrad (I := I) g r s j Ψ)‖ =
      ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖ := by
  have hnn1 : 0 ≤ ‖iteratedCovGrad (I := I) g r (s + j) i
      (iteratedCovGrad (I := I) g r s j Ψ)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖ := norm_nonneg _
  have hsq : ‖iteratedCovGrad (I := I) g r (s + j) i
        (iteratedCovGrad (I := I) g r s j Ψ)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖ ^ 2 := by
    simp only [SmoothCcTensor.norm_def]
    rw [Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r
        ((s + j) + i),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g r
        (s + (j + i))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g r s j i Ψ x
  nlinarith [hsq, hnn1, hnn2,
    sq_nonneg (‖iteratedCovGrad (I := I) g r (s + j) i
        (iteratedCovGrad (I := I) g r s j Ψ)‖ -
      ‖iteratedCovGrad (I := I) g r s (j + i) Ψ‖)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
omit [CompactSpace M] in
private lemma normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (g : SmoothRiemannianMetric I M)
    {rz sz rw : ℕ} (Z : SmoothCcTensor g rz sz) (c : ℝ)
    (sw : ℕ → ℕ) (F : (i : ℕ) → SmoothCcTensor g rw (sw i)) (n : ℕ)
    (hpt : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g rz sz x (Z.toSection x) ≤
      c * ∑ i ∈ Finset.range n,
        riemannianFiberNormSq (I := I) (M := M) g rw (sw i) x ((F i).toSection x)) :
    ‖Z‖ ^ 2 ≤ c * ∑ i ∈ Finset.range n, ‖F i‖ ^ 2 := by
  have hint : MeasureTheory.Integrable
      (fun x => c * ∑ i ∈ Finset.range n,
        riemannianFiberNormSq (I := I) (M := M) g rw (sw i) x ((F i).toSection x))
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.Integrable.const_mul ?_ c
    exact MeasureTheory.integrable_finsetSum _ (fun i _ =>
      Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g rw (sw i) (F i))
  have h1 := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g rz sz
    Z _ hint hpt
  rw [MeasureTheory.integral_const_mul] at h1
  rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g rw (sw i) (F i))] at h1
  refine le_trans h1 (le_of_eq ?_)
  refine congrArg (fun t => c * t) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g rw (sw i)]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma covGrad_eq_iteratedCovGrad_one (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r s X = iteratedCovGrad (I := I) g r s 1 X := rfl

end BalLadder

end Elliptic.ConnectionLaplacian
end Analysis

namespace Analysis
namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

section BalLadder

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

private lemma shift_sq_sum_le (u : ℕ → ℝ) (hu : ∀ b, 0 ≤ u b) (j m : ℕ) (hm : m ≤ 2) :
    ∑ i ∈ Finset.range (1 + j), (u (i + m)) ^ 2 ≤ (∑ b ∈ Finset.range (j + 3), u b) ^ 2 := by
  have h1 : ∑ i ∈ Finset.range (1 + j), (u (i + m)) ^ 2 =
      ∑ b ∈ Finset.image (· + m) (Finset.range (1 + j)), (u b) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [h1]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => sq_nonneg _))
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hu b))
  intro b hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  have := Finset.mem_range.mp hi
  exact Finset.mem_range.mpr (by omega)

omit [I.Boundaryless] in
private lemma pointwiseTensorCurvRS_jet_le (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (j : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r (s + 1) j
            (pointwiseTensorCurvRS (I := I) (M := M) g r s S)‖ ≤
          K j * ∑ b ∈ Finset.range (j + 3), ‖iteratedCovGrad (I := I) g r s b S‖ := by
  classical
  obtain ⟨Q₀, Q₁, Q₂, hQ⟩ :=
    exists_pointwiseTensorCurvRS_homField_jetDecomposition (I := I) (M := M) g r s
  obtain ⟨cc₀, hcc₀_nn, hcc₀⟩ :=
    Calculus.CovariantDerivative.exists_homTensorRSFieldApply_iteratedCovGrad_window_bound (I := I) (M := M) g r s (s + 1) Q₀
  obtain ⟨cc₁, hcc₁_nn, hcc₁⟩ :=
    Calculus.CovariantDerivative.exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g r s 1 (s + 1) Q₁
  obtain ⟨cc₂, hcc₂_nn, hcc₂⟩ :=
    Calculus.CovariantDerivative.exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g r s 2 (s + 1) Q₂
  refine ⟨fun j => Real.sqrt (cc₀ j) + Real.sqrt (cc₁ j) + Real.sqrt (cc₂ j),
    fun j => by positivity, fun j S => ?_⟩
  set Sj : ℝ := ∑ b ∈ Finset.range (j + 3), ‖iteratedCovGrad (I := I) g r s b S‖ with hSj_def
  have hSj_nn : 0 ≤ Sj := Finset.sum_nonneg (fun b _ => norm_nonneg _)
  have h₀ : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S)‖ ≤ Real.sqrt (cc₀ j) * Sj := by
    have hsq := ConnectionLaplacian.normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (I := I) (M := M) g
      (iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S))
      (cc₀ j) (fun i => s + i)
      (fun i => iteratedCovGrad (I := I) g r s i S) (j + 1) (fun x => hcc₀ S j x)
    have hsum_le : ∑ i ∈ Finset.range (j + 1),
        ‖iteratedCovGrad (I := I) g r s i S‖ ^ 2 ≤ Sj ^ 2 := by
      have := shift_sq_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b => norm_nonneg _) j 0 (by omega)
      simpa [Nat.add_comm 1 j] using this
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hSj_nn)
    rw [mul_pow, Real.sq_sqrt (hcc₀_nn j)]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_le (hcc₀_nn j))
  have h₁ : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
        (iteratedCovGrad (I := I) g r s 1 S))‖ ≤ Real.sqrt (cc₁ j) * Sj := by
    have hsq := ConnectionLaplacian.normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (I := I) (M := M) g
      (iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (iteratedCovGrad (I := I) g r s 1 S)))
      (cc₁ j) (fun i => s + (i + 1))
      (fun i => iteratedCovGrad (I := I) g r s (i + 1) S) (1 + j) (fun x => hcc₁ S j x)
    have hsum_le : ∑ i ∈ Finset.range (1 + j),
        ‖iteratedCovGrad (I := I) g r s (i + 1) S‖ ^ 2 ≤ Sj ^ 2 :=
      shift_sq_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b => norm_nonneg _) j 1 (by omega)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hSj_nn)
    rw [mul_pow, Real.sq_sqrt (hcc₁_nn j)]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_le (hcc₁_nn j))
  have h₂ : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
        (iteratedCovGrad (I := I) g r s 2 S))‖ ≤ Real.sqrt (cc₂ j) * Sj := by
    have hsq := ConnectionLaplacian.normSq_le_sum_normSq_of_pointwise_fiberNormSq_window (I := I) (M := M) g
      (iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
          (iteratedCovGrad (I := I) g r s 2 S)))
      (cc₂ j) (fun i => s + (i + 2))
      (fun i => iteratedCovGrad (I := I) g r s (i + 2) S) (1 + j) (fun x => hcc₂ S j x)
    have hsum_le : ∑ i ∈ Finset.range (1 + j),
        ‖iteratedCovGrad (I := I) g r s (i + 2) S‖ ^ 2 ≤ Sj ^ 2 :=
      shift_sq_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
        (fun b => norm_nonneg _) j 2 (by omega)
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hSj_nn)
    rw [mul_pow, Real.sq_sqrt (hcc₂_nn j)]
    exact le_trans hsq (mul_le_mul_of_nonneg_left hsum_le (hcc₂_nn j))
  have htri : ‖iteratedCovGrad (I := I) g r (s + 1) j
      (pointwiseTensorCurvRS (I := I) (M := M) g r s S)‖ ≤
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S)‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (covGrad (I := I) (M := M) g r s S))‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
          (iteratedCovGrad (I := I) g r s 2 S))‖ := by
    rw [hQ S, iteratedCovGrad_add, iteratedCovGrad_add]
    refine le_trans (norm_add_le _ _) ?_
    have h := norm_add_le
      (iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S))
      (iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (covGrad (I := I) (M := M) g r s S)))
    linarith
  have hcov1 : covGrad (I := I) (M := M) g r s S = iteratedCovGrad (I := I) g r s 1 S := rfl
  rw [hcov1] at htri
  refine le_trans htri ?_
  calc ‖iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S)‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
          (iteratedCovGrad (I := I) g r s 1 S))‖ +
      ‖iteratedCovGrad (I := I) g r (s + 1) j
        (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
          (iteratedCovGrad (I := I) g r s 2 S))‖
      ≤ Real.sqrt (cc₀ j) * Sj + Real.sqrt (cc₁ j) * Sj + Real.sqrt (cc₂ j) * Sj :=
        add_le_add (add_le_add h₀ h₁) h₂
    _ = (Real.sqrt (cc₀ j) + Real.sqrt (cc₁ j) + Real.sqrt (cc₂ j)) * Sj := by ring

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma shift_sum_le (u : ℕ → ℝ) (hu : ∀ b, 0 ≤ u b) (k m n : ℕ)
    (hkm : ∀ i < k, i + m < n) :
    ∑ b ∈ Finset.range k, u (b + m) ≤ ∑ b ∈ Finset.range n, u b := by
  have h1 : ∑ b ∈ Finset.range k, u (b + m) =
      ∑ b ∈ Finset.image (· + m) (Finset.range k), u b := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => hu b)
  intro b hb
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
  exact Finset.mem_range.mpr (hkm i (Finset.mem_range.mp hi))

omit [I.Boundaryless] in
theorem exists_norm_iteratedCovGrad_connLap_commutator_le
    (g : SmoothRiemannianMetric I M) (r s m : ℕ) :
    ∃ K : ℕ → ℝ, (∀ j, 0 ≤ K j) ∧
      ∀ (j : ℕ) (S : SmoothCcTensor g r s),
        ‖iteratedCovGrad (I := I) g r (s + m) j
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + m)
                (iteratedCovGrad (I := I) g r s m S) -
              iteratedCovGrad (I := I) g r s m
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S))‖ ≤
          K j * ∑ b ∈ Finset.range (m + j + 2), ‖iteratedCovGrad (I := I) g r s b S‖ := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_refl 0, fun j S => ?_⟩
    have hz : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + 0)
          (iteratedCovGrad (I := I) g r s 0 S) -
        iteratedCovGrad (I := I) g r s 0 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S) = 0 := by
      simp only [iteratedCovGrad_zero]
      exact sub_self _
    rw [hz, DifferentialGeometry.Analysis.Sobolev.iteratedCovGrad_zero_section, norm_zero, zero_mul]
  | succ m ih =>
    obtain ⟨Km, hKm_nn, hKm⟩ := ih
    obtain ⟨Kp, hKp_nn, hKp⟩ := pointwiseTensorCurvRS_jet_le (I := I) (M := M) g r (s + m)
    refine ⟨fun j => Kp j + Km (j + 1), fun j => add_nonneg (hKp_nn j) (hKm_nn (j + 1)),
      fun j S => ?_⟩
    set Y : SmoothCcTensor g r (s + m) := iteratedCovGrad (I := I) g r s m S with hY_def
    set Cm : SmoothCcTensor g r (s + m) :=
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + m) Y -
        iteratedCovGrad (I := I) g r s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)
      with hCm_def
    have hid : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + (m + 1))
          (iteratedCovGrad (I := I) g r s (m + 1) S) -
        iteratedCovGrad (I := I) g r s (m + 1) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S) =
        pointwiseTensorCurvRS (I := I) (M := M) g r (s + m) Y +
          covGrad (I := I) (M := M) g r (s + m) Cm := by
      rw [iteratedCovGrad_succ, iteratedCovGrad_succ, hCm_def]
      rw [covGrad_sub (I := I) (M := M) g r (s + m)]
      change DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r ((s + m) + 1)
          (covGrad (I := I) (M := M) g r (s + m) Y) -
          covGrad (I := I) (M := M) g r (s + m)
            (iteratedCovGrad (I := I) g r s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)) =
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r ((s + m) + 1)
            (covGrad (I := I) (M := M) g r (s + m) Y) -
          covGrad (I := I) (M := M) g r (s + m)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + m) Y)) +
        (covGrad (I := I) (M := M) g r (s + m) (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r (s + m) Y) -
          covGrad (I := I) (M := M) g r (s + m)
            (iteratedCovGrad (I := I) g r s m (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s S)))
      abel
    rw [hid, iteratedCovGrad_add]
    refine le_trans (norm_add_le _ _) ?_
    have hpiece1 : ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
        (pointwiseTensorCurvRS (I := I) (M := M) g r (s + m) Y)‖ ≤
        Kp j * ∑ b ∈ Finset.range ((m + 1) + j + 2),
          ‖iteratedCovGrad (I := I) g r s b S‖ := by
      refine le_trans (hKp j Y) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKp_nn j)
      have hcomp : ∀ b, ‖iteratedCovGrad (I := I) g r (s + m) b Y‖ =
          ‖iteratedCovGrad (I := I) g r s (m + b) S‖ := fun b =>
        ConnectionLaplacian.iteratedCovGrad_norm_comp (I := I) (M := M) g r s m b S
      calc ∑ b ∈ Finset.range (j + 3), ‖iteratedCovGrad (I := I) g r (s + m) b Y‖
          = ∑ b ∈ Finset.range (j + 3),
              ‖iteratedCovGrad (I := I) g r s (b + m) S‖ := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [hcomp b, show m + b = b + m from by omega]
        _ ≤ ∑ b ∈ Finset.range ((m + 1) + j + 2),
              ‖iteratedCovGrad (I := I) g r s b S‖ :=
            shift_sum_le (fun b => ‖iteratedCovGrad (I := I) g r s b S‖)
              (fun b => norm_nonneg _) (j + 3) m ((m + 1) + j + 2) (fun i hi => by omega)
    have hpiece2 : ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
        (covGrad (I := I) (M := M) g r (s + m) Cm)‖ ≤
        Km (j + 1) * ∑ b ∈ Finset.range ((m + 1) + j + 2),
          ‖iteratedCovGrad (I := I) g r s b S‖ := by
      have hnc : ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
          (covGrad (I := I) (M := M) g r (s + m) Cm)‖ =
          ‖iteratedCovGrad (I := I) g r (s + m) (1 + j) Cm‖ := by
        rw [ConnectionLaplacian.covGrad_eq_iteratedCovGrad_one (I := I) (M := M) g r (s + m) Cm]
        exact ConnectionLaplacian.iteratedCovGrad_norm_comp (I := I) (M := M) g r (s + m) 1 j Cm
      rw [hnc, show 1 + j = j + 1 from by omega]
      refine le_trans (hKm (j + 1) S) ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKm_nn (j + 1))
      have hsub : Finset.range (m + (j + 1) + 2) ⊆ Finset.range ((m + 1) + j + 2) :=
        fun x hx => Finset.mem_range.mpr
          (by have := Finset.mem_range.mp hx; omega)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => norm_nonneg _)
    calc ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
          (pointwiseTensorCurvRS (I := I) (M := M) g r (s + m) Y)‖ +
        ‖iteratedCovGrad (I := I) g r ((s + m) + 1) j
          (covGrad (I := I) (M := M) g r (s + m) Cm)‖
        ≤ Kp j * ∑ b ∈ Finset.range ((m + 1) + j + 2),
              ‖iteratedCovGrad (I := I) g r s b S‖ +
            Km (j + 1) * ∑ b ∈ Finset.range ((m + 1) + j + 2),
              ‖iteratedCovGrad (I := I) g r s b S‖ := add_le_add hpiece1 hpiece2
      _ = (Kp j + Km (j + 1)) * ∑ b ∈ Finset.range ((m + 1) + j + 2),
            ‖iteratedCovGrad (I := I) g r s b S‖ := by ring

end BalLadder

end Elliptic
end Analysis
end DifferentialGeometry

end

end JetTowerSource
