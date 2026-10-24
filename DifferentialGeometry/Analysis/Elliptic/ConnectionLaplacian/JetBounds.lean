import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.RoughLaplacianSecondDerivative
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Pointwise.Basic
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_zero)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem iteratedCovGrad_connectionLaplacian_commutator_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∀ p, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + m + p) x
            ((iteratedCovGrad (I := I) g 0 (s + m) p
              (rawTensorConnLapSmooth (I := I) g 0 (s + m)
                  (iteratedCovGrad (I := I) g 0 s m T) -
                iteratedCovGrad (I := I) g 0 s m
                  (rawTensorConnLapSmooth (I := I) g 0 s T))).toSection x) ≤
          C * ∑ a ∈ Finset.range (m + p + 1),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
              ((iteratedCovGrad (I := I) g 0 s a T).toSection x) := by
  revert s
  induction m with
  | zero =>
    intro s p
    refine ⟨0, le_refl 0, fun T x => ?_⟩
    have hcomm0 :
        rawTensorConnLapSmooth (I := I) g 0 (s + 0) (iteratedCovGrad (I := I) g 0 s 0 T) -
            iteratedCovGrad (I := I) g 0 s 0 (rawTensorConnLapSmooth (I := I) g 0 s T) =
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
        rawTensorConnLapSmooth (I := I) g 0 (s + (m + 1))
              (iteratedCovGrad (I := I) g 0 s (m + 1) T) -
            iteratedCovGrad (I := I) g 0 s (m + 1)
              (rawTensorConnLapSmooth (I := I) g 0 s T) =
          pointwiseTensorCurv (I := I) (M := M) g (s + m)
              (iteratedCovGrad (I := I) g 0 s m T) +
            covGrad (I := I) (M := M) g 0 (s + m)
              (rawTensorConnLapSmooth (I := I) g 0 (s + m)
                  (iteratedCovGrad (I := I) g 0 s m T) -
                iteratedCovGrad (I := I) g 0 s m
                  (rawTensorConnLapSmooth (I := I) g 0 s T)) := by
      rw [iteratedCovGrad_succ (I := I) (M := M) g 0 s m T,
        iteratedCovGrad_succ (I := I) (M := M) g 0 s m
          (rawTensorConnLapSmooth (I := I) g 0 s T)]
      change rawTensorConnLapSmooth (I := I) g 0 (s + m + 1)
            (covGrad (I := I) (M := M) g 0 (s + m) (iteratedCovGrad (I := I) g 0 s m T)) -
          covGrad (I := I) (M := M) g 0 (s + m)
            (iteratedCovGrad (I := I) g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s T)) =
        pointwiseTensorCurv (I := I) (M := M) g (s + m) (iteratedCovGrad (I := I) g 0 s m T) +
          covGrad (I := I) (M := M) g 0 (s + m)
            (rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad (I := I) g 0 s m T) -
              iteratedCovGrad (I := I) g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s T))
      rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g (s + m)
          (iteratedCovGrad (I := I) g 0 s m T),
        covGrad_sub (I := I) (M := M) g 0 (s + m)]
      abel
    set comm_m : SmoothCcTensor g 0 (s + m) :=
      rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad (I := I) g 0 s m T) -
        iteratedCovGrad (I := I) g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s T) with hcomm_m
    set gradm : SmoothCcTensor g 0 (s + m) := iteratedCovGrad (I := I) g 0 s m T with hgradm
    set fullSum : ℝ := ∑ a ∈ Finset.range (m + 1 + p + 1),
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
        ((iteratedCovGrad (I := I) g 0 s a T).toSection x) with hfullSum
    have hfullSum_nn : 0 ≤ fullSum :=
      Finset.sum_nonneg (fun a _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + a) x _)
    have happ :
        (iteratedCovGrad (I := I) g 0 (s + (m + 1)) p
            (rawTensorConnLapSmooth (I := I) g 0 (s + (m + 1))
                (iteratedCovGrad (I := I) g 0 s (m + 1) T) -
              iteratedCovGrad (I := I) g 0 s (m + 1)
                (rawTensorConnLapSmooth (I := I) g 0 s T))).toSection x =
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
        exact riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 s m a T x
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
      have h := riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 (s + m) 1 p comm_m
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
