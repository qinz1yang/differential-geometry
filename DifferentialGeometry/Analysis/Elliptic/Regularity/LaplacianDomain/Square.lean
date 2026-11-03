module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import all DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff ENNReal BigOperators RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private lemma sub_rearrange_three {α : Type*} [AddCommGroup α] {a b c d : α}
    (h : a = b - c - d) : c = b - a - d := by
  have hcomp : c = b - (b - c - d) - d := by abel
  rw [← h] at hcomp
  exact hcomp

private theorem gradInnerCLM_eq_two_inv_preimageDiff_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    (2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h =
      smoothMulLp (I := I) (M := M) g φ
          (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) -
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ -
        smoothMulLp (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ)
          (H1ComplToLp (I := I) (M := M) g u_h) := by
  classical
  have h_preimage :=
    laplacianDomain_preimage_smoothMulH1Compl (I := I) (M := M) g φ hu_dom
  unfold leibnizCompensatedSourceOfSmoothFactor at h_preimage
  have h_diff_eq :
      H1ComplToLp (I := I) (M := M) g u_h -
        laplacianOp (I := I) (M := M) g ⟨u_h, hu_dom⟩ =
      laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩ := by
    rw [laplacianOp_apply]
    abel
  rw [h_diff_eq] at h_preimage
  have h_residual_apply := leibnizCompensatedSourceResidualCLMOfSmoothFactor_apply
    (I := I) (M := M) g φ u_h
  rw [h_residual_apply] at h_preimage
  have h_rearrange :
      smoothMulLp (I := I) (M := M) g φ
          (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) +
        (-((2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h) -
          smoothMulLp (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ)
            (H1ComplToLp (I := I) (M := M) g u_h)) =
      laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ :=
    h_preimage.symm
  rw [← h_rearrange]
  abel

private noncomputable def preimageLiftAux
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1Compl (I := I) (M := M) g :=
  Classical.choose (laplacianDomainPow_two_preimage_eq (I := I) (M := M) g hu_h)

private lemma preimageLiftAux_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    preimageLiftAux (I := I) (M := M) g hu_h ∈
      laplacianDomain (I := I) (M := M) g :=
  (Classical.choose_spec (laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).1

private lemma H1ComplToLp_preimageLiftAux
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1ComplToLp (I := I) (M := M) g
        (preimageLiftAux (I := I) (M := M) g hu_h) =
      laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩ :=
  (Classical.choose_spec (laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).2

private theorem smoothMulLp_preimage_in_image_laplacianDomain_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulLp (I := I) (M := M) g φ
        (laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h⟩) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have hvH_mem := preimageLiftAux_mem_laplacianDomain (I := I) (M := M) g hu_h
  have h_sM_mem := smoothMulH1Compl_mem_laplacianDomain
    (I := I) (M := M) g φ hvH_mem
  refine ⟨smoothMulH1Compl (I := I) (M := M) g φ
    (preimageLiftAux (I := I) (M := M) g hu_h), ?_, ?_⟩
  · exact h_sM_mem
  · rw [H1ComplToLp_smoothMulH1Compl]
    rw [H1ComplToLp_preimageLiftAux]

private theorem smoothMulLp_DeltaPhi_in_image_laplacianDomain_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ laplacianDomain (I := I) (M := M) g) :
    smoothMulLp (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ)
        (H1ComplToLp (I := I) (M := M) g u_h) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have h_sM_mem := smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g
    (smoothLaplacianBundle (I := I) (M := M) g φ) hu_dom
  refine ⟨smoothMulH1Compl (I := I) (M := M) g
    (smoothLaplacianBundle (I := I) (M := M) g φ) u_h, ?_, ?_⟩
  · exact h_sM_mem
  · rw [H1ComplToLp_smoothMulH1Compl]

private theorem smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_grad : gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  classical
  have hu_dom := laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 hu_h
  have h_lp_identity :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ =
        smoothMulLp (I := I) (M := M) g φ
            (laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) -
          (2 : ℝ) • gradInnerCLM (I := I) (M := M) g φ u_h -
          smoothMulLp (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ)
            (H1ComplToLp (I := I) (M := M) g u_h) := by
    have h := gradInnerCLM_eq_two_inv_preimageDiff_aux
      (I := I) (M := M) g φ hu_dom
    exact sub_rearrange_three h
  have h1 := smoothMulLp_preimage_in_image_laplacianDomain_aux
    (I := I) (M := M) g φ hu_h
  obtain ⟨w1, hw1_dom, hw1_eq⟩ := h1
  obtain ⟨w2, hw2_dom, hw2_eq⟩ := h_grad
  have h3 := smoothMulLp_DeltaPhi_in_image_laplacianDomain_aux
    (I := I) (M := M) g φ hu_dom
  obtain ⟨w3, hw3_dom, hw3_eq⟩ := h3
  have h_in_image :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ ∈
        Set.image (H1ComplToLp (I := I) (M := M) g)
          (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
    refine ⟨w1 - (2 : ℝ) • w2 - w3, ?_, ?_⟩
    · refine sub_mem (sub_mem hw1_dom ?_) hw3_dom
      exact (laplacianDomain (I := I) (M := M) g).smul_mem (2 : ℝ) hw2_dom
    · rw [map_sub, map_sub, map_smul]
      rw [hw1_eq, hw2_eq, hw3_eq]
      exact h_lp_identity.symm
  obtain ⟨w, hw_dom, hw_eq⟩ := h_in_image
  obtain ⟨f, hf⟩ := (laplacianDomain_mem_iff (I := I) (M := M) g).mp hw_dom
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [laplacianDomainPow_succ_mem_iff]
  refine ⟨f, ?_⟩
  rw [iteratedResolventL2_one]
  have h1 : (smoothMulH1Compl (I := I) (M := M) g φ u_h : H1Compl g) =
      Laplacian.resolvent (I := I) (M := M) g
        (laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩) := by
    rw [resolvent_laplacianDomain_preimage_eq]
  rw [h1]
  congr 1
  rw [← hw_eq]
  rw [hf]
  rfl

private theorem gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_sM : smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have hu_dom := laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 hu_h
  have h_sM_dom := laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 h_sM
  have h_preimage_unique :
      laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ =
        laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h, h_sM_dom⟩ := by
    rfl
  have h_identity := gradInnerCLM_eq_two_inv_preimageDiff_aux
    (I := I) (M := M) g φ hu_dom
  have h1 := smoothMulLp_preimage_in_image_laplacianDomain_aux
    (I := I) (M := M) g φ hu_h
  obtain ⟨w1, hw1_dom, hw1_eq⟩ := h1
  have w2_eq := H1ComplToLp_preimageLiftAux (I := I) (M := M) g h_sM
  have w2_dom := preimageLiftAux_mem_laplacianDomain (I := I) (M := M) g h_sM
  have h3 := smoothMulLp_DeltaPhi_in_image_laplacianDomain_aux
    (I := I) (M := M) g φ hu_dom
  obtain ⟨w3, hw3_dom, hw3_eq⟩ := h3
  refine ⟨(1/2 : ℝ) • (w1 - preimageLiftAux (I := I) (M := M) g h_sM - w3), ?_, ?_⟩
  · refine (laplacianDomain (I := I) (M := M) g).smul_mem (1/2 : ℝ) ?_
    refine sub_mem (sub_mem hw1_dom w2_dom) hw3_dom
  · rw [map_smul, map_sub, map_sub]
    rw [hw1_eq, w2_eq, hw3_eq]
    rw [h_preimage_unique.symm]
    rw [← h_identity]
    rw [smul_smul]
    norm_num

theorem _root_.DifferentialGeometry.Analysis.smoothMul_mem_laplacianDomainPow_two_iff_gradInner_mem
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 ↔
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  refine ⟨gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two_aux
    (I := I) (M := M) g φ hu_h, ?_⟩
  exact smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image_aux
    (I := I) (M := M) g φ hu_h

end Laplacian
end Analysis
end DifferentialGeometry

end
