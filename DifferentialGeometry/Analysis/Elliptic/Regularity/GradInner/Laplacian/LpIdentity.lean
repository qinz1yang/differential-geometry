module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor
public import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import all DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic.Regularity.GradInner.Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

section

variable [NeZero (Module.finrank ℝ E)]

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_two_inv_preimageDiff
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    (2 : ℝ) • CLM.gradInnerCLM (I := I) (M := M) g φ u_h =
      SmoothScalar.smoothMulLp (I := I) (M := M) g φ
          (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) -
        Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ -
        SmoothScalar.smoothMulLp (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ)
          (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) := by
  classical
  have h_preimage :=
    laplacianDomain_preimage_smoothMulH1Compl (I := I) (M := M) g φ hu_dom
  unfold leibnizCompensatedSourceOfSmoothFactor at h_preimage
  have h_diff_eq :
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h -
        Operator.laplacianOp (I := I) (M := M) g ⟨u_h, hu_dom⟩ =
      Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩ := by
    rw [Operator.laplacianOp_apply]
    abel
  rw [h_diff_eq] at h_preimage
  have h_residual_apply := leibnizCompensatedSourceResidualCLMOfSmoothFactor_apply
    (I := I) (M := M) g φ u_h
  rw [h_residual_apply] at h_preimage
  have h_rearrange :
      SmoothScalar.smoothMulLp (I := I) (M := M) g φ
          (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) +
        (-((2 : ℝ) • CLM.gradInnerCLM (I := I) (M := M) g φ u_h) -
          SmoothScalar.smoothMulLp (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ)
            (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h)) =
      Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
          smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ :=
    h_preimage.symm
  rw [← h_rearrange]
  abel

noncomputable def preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    H1Compl (I := I) (M := M) g :=
  Classical.choose (Iterated.Bootstrap.laplacianDomainPow_two_preimage_eq (I := I) (M := M) g hu_h)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma preimageLift_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    preimageLift (I := I) (M := M) g hu_h ∈
      Operator.laplacianDomain (I := I) (M := M) g :=
  (Classical.choose_spec (Iterated.Bootstrap.laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma H1ComplToLp_preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (preimageLift (I := I) (M := M) g hu_h) =
      Operator.laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩ :=
  (Classical.choose_spec (Iterated.Bootstrap.laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).2

end

section

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

private lemma sub_rearrange_three {α : Type*} [AddCommGroup α] {a b c d : α}
    (h : a = b - c - d) : c = b - a - d := by
  have hcomp : c = b - (b - c - d) - d := by abel
  rw [← h] at hcomp
  exact hcomp

private theorem smoothMulLp_preimage_in_image_laplacianDomain_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    SmoothScalar.smoothMulLp (I := I) (M := M) g φ
        (Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨u_h, Iterated.laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h⟩) ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have hvH_mem := preimageLift_mem_laplacianDomain (I := I) (M := M) g hu_h
  have h_sM_mem := smoothMulH1Compl_mem_laplacianDomain
    (I := I) (M := M) g φ hvH_mem
  refine ⟨smoothMulH1Compl (I := I) (M := M) g φ
    (preimageLift (I := I) (M := M) g hu_h), ?_, ?_⟩
  · exact h_sM_mem
  · rw [H1ComplToLp_smoothMulH1Compl]
    rw [H1ComplToLp_preimageLift]

private theorem smoothMulLp_DeltaPhi_in_image_laplacianDomain_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_dom : u_h ∈ Operator.laplacianDomain (I := I) (M := M) g) :
    SmoothScalar.smoothMulLp (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ)
        (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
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
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_grad : CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 := by
  classical
  have hu_dom := Iterated.laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 hu_h
  have h_lp_identity :
      Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ =
        SmoothScalar.smoothMulLp (I := I) (M := M) g φ
            (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨u_h, hu_dom⟩) -
          (2 : ℝ) • CLM.gradInnerCLM (I := I) (M := M) g φ u_h -
          SmoothScalar.smoothMulLp (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ)
            (LaplacianDomain.H1ComplToLp (I := I) (M := M) g u_h) := by
    have h := gradInnerCLM_eq_two_inv_preimageDiff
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
      Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ ∈
        Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
          (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
    refine ⟨w1 - (2 : ℝ) • w2 - w3, ?_, ?_⟩
    · refine sub_mem (sub_mem hw1_dom ?_) hw3_dom
      exact (Operator.laplacianDomain (I := I) (M := M) g).smul_mem (2 : ℝ) hw2_dom
    · rw [map_sub, map_sub, map_smul]
      rw [hw1_eq, hw2_eq, hw3_eq]
      exact h_lp_identity.symm
  obtain ⟨w, hw_dom, hw_eq⟩ := h_in_image
  obtain ⟨f, hf⟩ := (Operator.laplacianDomain_mem_iff (I := I) (M := M) g).mp hw_dom
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [Iterated.laplacianDomainPow_succ_mem_iff]
  refine ⟨f, ?_⟩
  rw [Iterated.iteratedResolventL2_one]
  have h1 : (smoothMulH1Compl (I := I) (M := M) g φ u_h : H1Compl g) =
      Operator.resolvent (I := I) (M := M) g
        (Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩) := by
    rw [Operator.resolvent_laplacianDomain_preimage_eq]
  rw [h1]
  congr 1
  rw [← hw_eq]
  rw [hf]
  rfl

private theorem gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two_aux
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_sM : smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  have hu_dom := Iterated.laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 hu_h
  have h_sM_dom := Iterated.laplacianDomainPow_succ_subset_laplacianDomain
    (I := I) (M := M) g 1 h_sM
  have h_preimage_unique :
      Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h,
            smoothMulH1Compl_mem_laplacianDomain (I := I) (M := M) g φ hu_dom⟩ =
        Operator.laplacianDomain.preimage (I := I) (M := M) g
          ⟨smoothMulH1Compl (I := I) (M := M) g φ u_h, h_sM_dom⟩ := by
    rfl
  have h_identity := gradInnerCLM_eq_two_inv_preimageDiff
    (I := I) (M := M) g φ hu_dom
  have h1 := smoothMulLp_preimage_in_image_laplacianDomain_aux
    (I := I) (M := M) g φ hu_h
  obtain ⟨w1, hw1_dom, hw1_eq⟩ := h1
  have w2_eq := H1ComplToLp_preimageLift (I := I) (M := M) g h_sM
  have w2_dom := preimageLift_mem_laplacianDomain (I := I) (M := M) g h_sM
  have h3 := smoothMulLp_DeltaPhi_in_image_laplacianDomain_aux
    (I := I) (M := M) g φ hu_dom
  obtain ⟨w3, hw3_dom, hw3_eq⟩ := h3
  refine ⟨(1/2 : ℝ) • (w1 - preimageLift (I := I) (M := M) g h_sM - w3), ?_, ?_⟩
  · refine (Operator.laplacianDomain (I := I) (M := M) g).smul_mem (1/2 : ℝ) ?_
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
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 ↔
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  refine ⟨gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two_aux
    (I := I) (M := M) g φ hu_h, ?_⟩
  exact smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image_aux
    (I := I) (M := M) g φ hu_h

end



variable [NeZero (Module.finrank ℝ E)]

open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_grad : CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 :=
  (DifferentialGeometry.Analysis.smoothMul_mem_laplacianDomainPow_two_iff_gradInner_mem
    (I := I) (M := M) g φ hu_h).mpr h_grad

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_sM : smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  (DifferentialGeometry.Analysis.smoothMul_mem_laplacianDomainPow_two_iff_gradInner_mem
    (I := I) (M := M) g φ hu_h).mp h_sM

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 ↔
    CLM.gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  DifferentialGeometry.Analysis.smoothMul_mem_laplacianDomainPow_two_iff_gradInner_mem
    (I := I) (M := M) g φ hu_h

noncomputable def gradInnerSmoothBundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    SmoothScalar g where
  toFun := fun x => g.inner x (gradFun (I := I) g (φ : C^∞⟮I, M; ℝ⟯) x)
    (gradFun (I := I) g v.toFun x)
  smooth := by
    let vSmooth : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨v.toFun, v.smooth⟩
    have h := contMDiff_g_inner_of_smooth_sections (I := I) (M := M) g
      (gradG (I := I) g φ) (gradG (I := I) g vSmooth)
    refine h.congr ?_
    intro x
    change g.inner x ((gradG (I := I) g φ :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x)
          ((gradG (I := I) g vSmooth :
            Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x) =
        g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v.toFun x)
    rw [grad_g_apply, grad_g_apply]
    rw [show (vSmooth : M → ℝ) = v.toFun from rfl]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerSmoothBundle_apply
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    (v : SmoothScalar g) (x : M) :
    (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun x =
      g.inner x (gradFun (I := I) g φ x) (gradFun (I := I) g v.toFun x) := rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerSmooth_eq_smoothToLp_bundle
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    CLM.gradInnerSmooth (I := I) (M := M) g φ v =
      LaplacianDomain.smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) := by
  apply MeasureTheory.Lp.ext
  refine (CLM.gradInnerSmooth_coeFn (I := I) (M := M) g φ v).trans ?_
  refine (MemLp.coeFn_toLp (gradInnerSmoothBundle (I := I) (M := M) g φ v).memLp_two).symm.trans ?_
  refine Filter.Eventually.of_forall ?_
  intro x; rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (LaplacianDomain.H1ComplToLp (I := I) (M := M) g)
        (Operator.laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  refine ⟨smoothToH1Compl (I := I) (M := M) g
    (gradInnerSmoothBundle (I := I) (M := M) g φ v), ?_, ?_⟩
  · exact Operator.smoothToH1Compl_mem_laplacianDomain
      (I := I) (M := M) (gradInnerSmoothBundle (I := I) (M := M) g φ v)
  · rw [LaplacianDomain.H1ComplToLp_smoothToH1Compl]
    rw [CLM.gradInnerCLM_smoothToH1Compl]
    rw [gradInnerSmooth_eq_smoothToLp_bundle]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothToH1Compl_mem_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g v ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 := by
  classical
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [Iterated.laplacianDomainPow_succ_mem_iff]
  refine ⟨LaplacianDomain.smoothToLp (I := I) (M := M) g
    v.oneSubLapClassical.oneSubLapClassical, ?_⟩
  rw [Iterated.iteratedResolventL2_one]
  rw [Operator.smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) v]
  congr 1
  rw [show Spectral.Scalar.resolventL2 (I := I) (M := M) g
        (LaplacianDomain.smoothToLp (I := I) (M := M) g v.oneSubLapClassical.oneSubLapClassical) =
      LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (Operator.resolvent (I := I) (M := M) g
          (LaplacianDomain.smoothToLp (I := I) (M := M) g v.oneSubLapClassical.oneSubLapClassical)) from rfl]
  rw [← Operator.smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    v.oneSubLapClassical]
  rw [LaplacianDomain.H1ComplToLp_smoothToH1Compl]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_smoothToH1Compl_mem_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Iterated.laplacianDomainPow (I := I) (M := M) g 2 := by
  rw [smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)]
  exact gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (I := I) (M := M) g φ v


end Elliptic.Regularity.GradInner.Laplacian
end Analysis
end DifferentialGeometry

end
