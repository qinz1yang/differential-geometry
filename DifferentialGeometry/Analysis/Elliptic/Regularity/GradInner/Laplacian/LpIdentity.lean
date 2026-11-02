import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.Bootstrap.H2RegularitySuccessor
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Multiplication.H1Completion
import DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Square

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLpIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_two_inv_preimageDiff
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

noncomputable def preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1Compl (I := I) (M := M) g :=
  Classical.choose (laplacianDomainPow_two_preimage_eq (I := I) (M := M) g hu_h)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma preimageLift_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    preimageLift (I := I) (M := M) g hu_h ∈
      laplacianDomain (I := I) (M := M) g :=
  (Classical.choose_spec (laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma H1ComplToLp_preimageLift
    (g : SmoothRiemannianMetric I M)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    H1ComplToLp (I := I) (M := M) g
        (preimageLift (I := I) (M := M) g hu_h) =
      laplacianDomain.preimage (I := I) (M := M) g
        ⟨u_h, laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h⟩ :=
  (Classical.choose_spec (laplacianDomainPow_two_preimage_eq
    (I := I) (M := M) g hu_h)).2

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_of_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_grad : gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g))) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 :=
  (DifferentialGeometry.Analysis.smoothMul_mem_laplacianDomainPow_two_iff_gradInner_mem
    (I := I) (M := M) g φ hu_h).mpr h_grad

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_mem_image_of_smoothMulH1Compl_mem_pow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (h_sM : smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  (DifferentialGeometry.Analysis.smoothMul_mem_laplacianDomainPow_two_iff_gradInner_mem
    (I := I) (M := M) g φ hu_h).mp h_sM

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    smoothMulH1Compl (I := I) (M := M) g φ u_h ∈
      laplacianDomainPow (I := I) (M := M) g 2 ↔
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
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
    gradInnerSmooth (I := I) (M := M) g φ v =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) := by
  apply MeasureTheory.Lp.ext
  refine (gradInnerSmooth_coeFn (I := I) (M := M) g φ v).trans ?_
  refine (MemLp.coeFn_toLp (gradInnerSmoothBundle (I := I) (M := M) g φ v).memLp_two).symm.trans ?_
  refine Filter.Eventually.of_forall ?_
  intro x; rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  refine ⟨smoothToH1Compl (I := I) (M := M) g
    (gradInnerSmoothBundle (I := I) (M := M) g φ v), ?_, ?_⟩
  · exact smoothToH1Compl_mem_laplacianDomain
      (I := I) (M := M) (gradInnerSmoothBundle (I := I) (M := M) g φ v)
  · rw [H1ComplToLp_smoothToH1Compl]
    rw [gradInnerCLM_smoothToH1Compl]
    rw [gradInnerSmooth_eq_smoothToLp_bundle]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothToH1Compl_mem_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) :
    smoothToH1Compl (I := I) (M := M) g v ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  classical
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  rw [laplacianDomainPow_succ_mem_iff]
  refine ⟨smoothToLp (I := I) (M := M) g
    v.oneSubLapClassical.oneSubLapClassical, ?_⟩
  rw [iteratedResolventL2_one]
  rw [smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M) v]
  congr 1
  rw [show resolventL2 (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g v.oneSubLapClassical.oneSubLapClassical) =
      H1ComplToLp (I := I) (M := M) g
        (Laplacian.resolvent (I := I) (M := M) g
          (smoothToLp (I := I) (M := M) g v.oneSubLapClassical.oneSubLapClassical)) from rfl]
  rw [← smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    v.oneSubLapClassical]
  rw [H1ComplToLp_smoothToH1Compl]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothMulH1Compl_smoothToH1Compl_mem_laplacianDomainPow_two
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothMulH1Compl (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) ∈
      laplacianDomainPow (I := I) (M := M) g 2 := by
  rw [smoothMulH1Compl_mem_pow_two_iff_gradInnerCLM_mem_image
    (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)]
  exact gradInnerCLM_smoothToH1Compl_mem_image_laplacianDomain
    (I := I) (M := M) g φ v

end GradInnerLpIdentity
end Laplacian
end Analysis
end DifferentialGeometry

end
