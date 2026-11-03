module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Pointwise.FirstOrder.Section

@[expose] public section

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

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

theorem pointwiseTensorCurv_iteratedCovGrad_fiberNormSq_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
            ((iteratedCovGrad (I := I) g 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection x) ≤
          K p * ∑ a ∈ Finset.range (p + 2),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
              ((iteratedCovGrad (I := I) g 0 s a S).toSection x) := by
  classical
  obtain ⟨H_R, H_dR, hsec⟩ :=
    exists_pointwiseTensorCurv_firstOrder_homField_section (I := I) (M := M) g s
  obtain ⟨ccR, hccR_nn, hccR⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
  obtain ⟨ccdR, hccdR_nn, hccdR⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s (s + 1) H_dR
  refine ⟨fun p => 2 * ccR p + 2 * ccdR p,
    fun p => by have := hccR_nn p; have := hccdR_nn p; positivity, fun p S x => ?_⟩
  set F : ℕ → ℝ := fun a =>
    riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
      ((iteratedCovGrad (I := I) g 0 s a S).toSection x) with hF_def
  have hF_nn : ∀ a, 0 ≤ F a := fun a =>
    riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (s + a) x _
  set FULL : ℝ := ∑ a ∈ Finset.range (p + 2), F a with hFULL_def
  have hFULL_nn : 0 ≤ FULL := Finset.sum_nonneg (fun a _ => hF_nn a)
  set AR : SmoothCcTensor g 0 (s + 1) :=
    homTensorRSFieldApply (I := I) (M := M) g 0 (s + 1) (s + 1) H_R
      (covGrad (I := I) (M := M) g 0 s S)
    with hAR_def
  set AdR : SmoothCcTensor g 0 (s + 1) :=
    homTensorRSFieldApply (I := I) (M := M) g 0 s (s + 1) H_dR S with hAdR_def
  have hgradsplit :
      iteratedCovGrad (I := I) g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S) =
        iteratedCovGrad (I := I) g 0 (s + 1) p AR + iteratedCovGrad (I := I) g 0 (s + 1) p
          AdR := by
    rw [hsec S, ← hAR_def, ← hAdR_def, iteratedCovGrad_add (I := I) (M := M) g 0 (s + 1) p]
  have happ :
      (iteratedCovGrad (I := I) g 0 (s + 1) p
          (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection x =
        (iteratedCovGrad (I := I) g 0 (s + 1) p AR).toSection x +
          (iteratedCovGrad (I := I) g 0 (s + 1) p AdR).toSection x := by
    rw [hgradsplit, SmoothCcTensor.toSection_add]
    rfl
  rw [happ]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g 0 ((s + 1) + p) x
    ((iteratedCovGrad (I := I) g 0 (s + 1) p AR).toSection x)
    ((iteratedCovGrad (I := I) g 0 (s + 1) p AdR).toSection x)) ?_
  have hAR_w :
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad (I := I) g 0 (s + 1) p AR).toSection x) ≤
        ccR p * ∑ i ∈ Finset.range (p + 1), F (i + 1) := by
    have hcov1 : covGrad (I := I) (M := M) g 0 s S = iteratedCovGrad (I := I) g 0 s 1 S := rfl
    have h := hccR (iteratedCovGrad (I := I) g 0 s 1 S) p x
    rw [hAR_def, hcov1]
    refine h.trans_eq ?_
    refine congrArg (ccR p * ·) (Finset.sum_congr rfl (fun i _ => ?_))
    have hcomp := riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 s 1 i S x
    have harg : F (1 + i) = F (i + 1) := by rw [Nat.add_comm 1 i]
    rw [← harg, hF_def]
    exact hcomp
  have hAdR_w :
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
          ((iteratedCovGrad (I := I) g 0 (s + 1) p AdR).toSection x) ≤
        ccdR p * ∑ i ∈ Finset.range (p + 1), F i := by
    have h := hccdR S p x
    rw [hAdR_def]
    exact h.trans_eq (by rw [hF_def])
  have hsubR : ∑ i ∈ Finset.range (p + 1), F (i + 1) ≤ FULL := by
    rw [hFULL_def]
    have hIco : ∑ i ∈ Finset.range (p + 1), F (i + 1) =
        ∑ a ∈ Finset.Ico 1 (1 + (p + 1)), F a := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by congr 1; omega) (fun i _ => by rw [Nat.add_comm 1 i])
    rw [hIco]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hF_nn a)
    intro a ha
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_range]
    omega
  have hsubdR : ∑ i ∈ Finset.range (p + 1), F i ≤ FULL := by
    rw [hFULL_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hF_nn a)
    intro a ha
    rw [Finset.mem_range] at ha ⊢
    omega
  calc 2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
            ((iteratedCovGrad (I := I) g 0 (s + 1) p AR).toSection x) +
          2 * riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
            ((iteratedCovGrad (I := I) g 0 (s + 1) p AdR).toSection x)
      ≤ 2 * (ccR p * ∑ i ∈ Finset.range (p + 1), F (i + 1)) +
          2 * (ccdR p * ∑ i ∈ Finset.range (p + 1), F i) :=
        add_le_add (by linarith [hAR_w]) (by linarith [hAdR_w])
    _ ≤ 2 * (ccR p * FULL) + 2 * (ccdR p * FULL) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsubR (hccR_nn p)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsubdR (hccdR_nn p)) (by norm_num)
    _ = (2 * ccR p + 2 * ccdR p) * FULL := by ring

theorem iteratedCovGrad_pointwiseTensorCurv_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∀ p, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g 0 s) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + p) x
            ((iteratedCovGrad (I := I) g 0 (s + 1) p
              (pointwiseTensorCurv (I := I) (M := M) g s S)).toSection x) ≤
          C * ∑ a ∈ Finset.range (p + 2),
            riemannianFiberNormSq (I := I) (M := M) g 0 (s + a) x
              ((iteratedCovGrad (I := I) g 0 s a S).toSection x) := by
  intro p
  obtain ⟨K, hK_nn, hK⟩ := pointwiseTensorCurv_iteratedCovGrad_fiberNormSq_bound
    (I := I) (M := M) g s
  exact ⟨K p, hK_nn p, fun S x => hK p S x⟩

end Curvature
end Geometry
end DifferentialGeometry

end
