module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceFrame
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Algebra
public import DifferentialGeometry.Analysis.Normed.Tensor.HilbertSchmidt

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS coframeS_apply riemannianFiberNormSq_eq_sum_componentS_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand riemannianFiberNormSq riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (tensor0S_uncurry_cons_eval_of_expansion)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem secondCovDeriv_unit_frame_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g 0 s) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (tensorSecondCovDeriv (I := I) g 0 s
          (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
          (fun y : M => S.toSection y) x) ≤
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1 + 1) x
        ((covGrad (I := I) (M := M) g 0 (s + 1)
            (covGrad (I := I) (M := M) g 0 s S)).toSection x) := by
  classical
  have hunit : g.inner x (smoothOrthoFrame (I := I) g x i x)
      (smoothOrthoFrame (I := I) g x i x) = 1 := by
    simpa using smoothOrthoFrame_orthonormal_at_center (I := I) g x i i
  refine DifferentialGeometry.Analysis.Normed.Tensor.riemannianFiberNormSq_twoSlotContraction_le (I := I) (M := M) g s x
    ((covGrad (I := I) (M := M) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s S)).toSection x)
    (smoothOrthoFrame (I := I) g x i x) (le_of_eq hunit)
    (tensorSecondCovDeriv (I := I) g 0 s
      (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
      (fun y : M => S.toSection y) x) (fun m => ?_)
  exact
    (DifferentialGeometry.Geometry.Curvature.tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval
    (I := I) (M := M) g s S (X := smoothOrthoFrame (I := I) g x i)
    (Y := smoothOrthoFrame (I := I) g x i)
    (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x i) x m).symm

omit [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLap_fiberNormSq_le_secondCovGrad
    (g : SmoothRiemannianMetric I M) (s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x
        ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toSection x) ≤
      ((Module.finrank ℝ E : ℝ)) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1 + 1) x
          ((covGrad (I := I) (M := M) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S)).toSection x) := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  set rhs : ℝ := riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1 + 1) x
      ((covGrad (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s S)).toSection x) with hrhs_def
  have hsum :
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toSection x =
        ∑ i : Fin n,
          tensorSecondCovDeriv (I := I) g 0 s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y) x := by
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply (I := I) (M := M) g 0 s S x]
    rw [rawTensorConnLap_eq_metricTraceHessian (I := I) g 0 s
      (fun y : M => S.toSection y) x]
    rw [metricTraceHessian_def (I := I) g 0 s (fun y : M => S.toSection y) x]
  rw [hsum]
  have hsub :
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (∑ i : Fin n,
            tensorSecondCovDeriv (I := I) g 0 s
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y) x) ≤
        ((Finset.univ : Finset (Fin n)).card : ℝ) *
          ∑ i : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 s x
              (tensorSecondCovDeriv (I := I) g 0 s
                (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => S.toSection y) x) :=
    riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g 0 s x Finset.univ _
  have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = (n : ℝ) := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hcard] at hsub
  have hterm : ∀ i : Fin n,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (tensorSecondCovDeriv (I := I) g 0 s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y) x) ≤ rhs := by
    intro i
    rw [hrhs_def]
    exact secondCovDeriv_unit_frame_fiberNormSq_le (I := I) (M := M) g s S x i
  have hsum_le :
      (∑ i : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (tensorSecondCovDeriv (I := I) g 0 s
            (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
            (fun y : M => S.toSection y) x)) ≤ (n : ℝ) * rhs := by
    calc (∑ i : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 s x
              (tensorSecondCovDeriv (I := I) g 0 s
                (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => S.toSection y) x))
          ≤ ∑ _i : Fin n, rhs := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (n : ℝ) * rhs := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc riemannianFiberNormSq (I := I) (M := M) g 0 s x
          (∑ i : Fin n,
            tensorSecondCovDeriv (I := I) g 0 s
              (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
              (fun y : M => S.toSection y) x)
      ≤ (n : ℝ) * ∑ i : Fin n,
            riemannianFiberNormSq (I := I) (M := M) g 0 s x
              (tensorSecondCovDeriv (I := I) g 0 s
                (smoothOrthoFrame (I := I) g x i) (smoothOrthoFrame (I := I) g x i)
                (fun y : M => S.toSection y) x) := hsub
    _ ≤ (n : ℝ) * ((n : ℝ) * rhs) := mul_le_mul_of_nonneg_left hsum_le hn_nn
    _ = (n : ℝ) ^ 2 * rhs := by ring

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem exists_rawConnLap_l2Norm_le_secondCovGrad_l2Norm_covariantTensor
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g 0 s),
        Integration.L2.Pairing.tensorL2Norm (I := I) g 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toFun ≤
          K * Integration.L2.Pairing.tensorL2Norm (I := I) g 0 (s + 1 + 1)
            (covGrad (I := I) (M := M) g 0 (s + 1)
              (covGrad (I := I) (M := M) g 0 s S)).toFun := by
  classical
  set n : ℕ := Module.finrank ℝ E with hn_def
  have hn_pos : 0 < n := by
    rw [hn_def]; exact Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))
  have hK1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  refine ⟨(n : ℝ), hK1, ?_⟩
  intro s S
  set HH : Integration.L2.SmoothSections.SmoothCcTensor g 0 (s + 1 + 1) :=
    covGrad (I := I) (M := M) g 0 (s + 1) (covGrad (I := I) (M := M) g 0 s S) with hHH_def
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
          ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S).toSection x) ≤
        (n : ℝ) ^ 2 * ∑ _i ∈ Finset.range 1,
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1 + 1) x (HH.toSection x) := by
    intro x
    rw [Finset.sum_const, Finset.card_range, one_nsmul]
    rw [hHH_def]
    exact rawConnLap_fiberNormSq_le_secondCovGrad (I := I) (M := M) g s S x
  have hpack :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S‖ ≤
        (n : ℝ) * ∑ _i ∈ Finset.range 1, ‖HH‖ :=
    Integration.L2.Tensor.tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum (I := I) (M := M) g 1
      (fun _ => s + 1 + 1) (fun _ => HH)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)
      (n : ℝ) (Nat.cast_nonneg n) hpt
  rw [Finset.sum_const, Finset.card_range, one_nsmul] at hpack
  rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def (I := I) (M := M)
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s S)] at hpack
  rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def (I := I) (M := M) HH] at hpack
  rw [hHH_def] at hpack
  exact hpack

end Elliptic
end Analysis
end DifferentialGeometry

end
