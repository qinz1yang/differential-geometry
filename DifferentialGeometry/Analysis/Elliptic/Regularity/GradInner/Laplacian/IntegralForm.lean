module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.ChristoffelDischarge
public import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.DensityExtension

@[expose] public section

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.SmoothCase

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lpInner_H1ComplToLp_oneSubLap_eq_lpInner_smooth_preimage
    (g : SmoothRiemannianMetric I M)
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (w : SmoothScalar g) :
    ⟪LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift,
        LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical⟫_ℝ =
      ⟪LaplacianDomain.smoothToLp (I := I) (M := M) g w,
        Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨w_lift, hw_lift⟩⟫_ℝ := by
  have h := Spectral.Scalar.resolventL2_symm (I := I) (M := M) g
    (Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨w_lift, hw_lift⟩)
    (LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical)
  rw [Spectral.Scalar.resolventL2_apply, Operator.resolvent_laplacianDomain_preimage_eq,
    Spectral.Scalar.resolventL2_apply, ← Operator.smoothToH1Compl_eq_resolvent_oneSubLap,
    LaplacianDomain.H1ComplToLp_smoothToH1Compl] at h
  exact h.trans (real_inner_comm _ _)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lpInner_gradInner_smooth_oneSubLap_eq_lpInner_smooth_preimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (h_witness : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h)
    (w : SmoothScalar g) :
    ⟪CLM.gradInnerCLM (I := I) (M := M) g φ u_h,
        LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical⟫_ℝ =
      ⟪LaplacianDomain.smoothToLp (I := I) (M := M) g w,
        Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨w_lift, hw_lift⟩⟫_ℝ := by
  rw [← h_witness]
  exact lpInner_H1ComplToLp_oneSubLap_eq_lpInner_smooth_preimage
    (I := I) (M := M) g hw_lift w

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_H1ComplToLp_oneSubLap_eq_integral_preimage_smooth
    (g : SmoothRiemannianMetric I M)
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (w : SmoothScalar g) :
    ∫ x, ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have h_abs := lpInner_H1ComplToLp_oneSubLap_eq_lpInner_smooth_preimage
    (I := I) (M := M) g hw_lift w
  rw [L2.inner_def, L2.inner_def] at h_abs
  have h_LHS_coe :
      ((LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        (fun x : M => w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x) := by
    have h := MemLp.coeFn_toLp w.oneSubLapClassical.memLp_two
    filter_upwards [h] with x hx
    change ((w.oneSubLapClassical.memLp_two.toLp _ :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x = _
    rw [hx]
    rfl
  have h_RHS_coe :
      ((LaplacianDomain.smoothToLp (I := I) (M := M) g w :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
          riemannianVolumeMeasure (I := I) (M := M) g]
        (fun x : M => w.toFun x) := MemLp.coeFn_toLp w.memLp_two
  have h_LHS_integral :
      ∫ a, @inner ℝ ℝ _
            (((LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) a)
            (((LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) a)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
              (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae ?_
    filter_upwards [h_LHS_coe] with x hx
    have h_inner_apply :
        @inner ℝ ℝ _
            (((LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) x)
            (((LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) x) =
          ((LaplacianDomain.smoothToLp (I := I) (M := M) g w.oneSubLapClassical :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            ((LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x := rfl
    rw [h_inner_apply]
    change _ * _ = _ * _
    rw [hx]
    ring
  have h_RHS_integral :
      ∫ a, @inner ℝ ℝ _
            (((LaplacianDomain.smoothToLp (I := I) (M := M) g w :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) a)
            (((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) a)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, w.toFun x *
              ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                  ⟨w_lift, hw_lift⟩ :
                  Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae ?_
    filter_upwards [h_RHS_coe] with x hx
    have h_inner_apply :
        @inner ℝ ℝ _
            (((LaplacianDomain.smoothToLp (I := I) (M := M) g w :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) x)
            (((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
                M → ℝ) x) =
          ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            ((LaplacianDomain.smoothToLp (I := I) (M := M) g w :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x := rfl
    rw [h_inner_apply]
    change _ * _ = _ * _
    rw [hx]
    ring
  rw [← h_LHS_integral, ← h_RHS_integral]
  exact h_abs

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_gradInner_oneSubLap_smooth_eq_integral_preimage_smooth
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (h_witness : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h)
    (w : SmoothScalar g) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [← h_witness]
  exact integral_H1ComplToLp_oneSubLap_eq_integral_preimage_smooth
    (I := I) (M := M) g hw_lift w

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_gradInner_oneSubLap_smooth_eq_integral_smoothCase
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (w : SmoothScalar g) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ
              (smoothToH1Compl (I := I) (M := M) g v) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((LaplacianDomain.smoothToLp (I := I) (M := M) g
                (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set w_lift : H1Compl (I := I) (M := M) g :=
    smoothGradInnerPreimage (I := I) (M := M) g φ v with hw_lift_def
  have hw_lift_mem : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g := by
    rw [hw_lift_def]
    exact smoothGradInnerPreimage_mem_laplacianDomain (I := I) (M := M) g φ v
  have hw_lift_eq : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) := by
    rw [hw_lift_def]
    exact H1ComplToLp_smoothGradInnerPreimage (I := I) (M := M) g φ v
  have h_main :=
    integral_gradInner_oneSubLap_smooth_eq_integral_preimage_smooth
      (I := I) (M := M) g φ hw_lift_mem hw_lift_eq w
  have h_preimage_eq :
      Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨w_lift, hw_lift_mem⟩ =
        LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical := by
    apply Operator.resolvent_injective (I := I) (M := M) g
    have h_lhs := Operator.resolvent_laplacianDomain_preimage_eq (I := I) (M := M) g
      ⟨w_lift, hw_lift_mem⟩
    rw [h_lhs]
    change w_lift = _
    rw [hw_lift_def]
    unfold smoothGradInnerPreimage
    exact Operator.smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
      (gradInnerSmoothBundle (I := I) (M := M) g φ v)
  rw [h_preimage_eq] at h_main
  exact h_main

theorem integral_gradInner_oneSubLap_smooth_eq_integral_rhs_of_variational
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h =
        LaplacianDomain.H1ComplToLp (I := I) (M := M) g
          (Operator.resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h)))
    (w : SmoothScalar g) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((gradInnerLaplacianRhs
                (I := I) (M := M) g φ hu_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set F : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h with hF_def
  set w_lift : H1Compl (I := I) (M := M) g :=
    Operator.resolvent (I := I) (M := M) g F with hw_lift_def
  have hw_lift_mem : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g := by
    rw [hw_lift_def]
    exact (Operator.laplacianDomain_mem_iff (I := I) (M := M) g).mpr ⟨F, rfl⟩
  have h_preimage_eq :
      Operator.laplacianDomain.preimage (I := I) (M := M) g ⟨w_lift, hw_lift_mem⟩ = F := by
    apply Operator.resolvent_injective (I := I) (M := M) g
    rw [Operator.resolvent_laplacianDomain_preimage_eq]
  have hw_lift_eq : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h := by
    rw [hw_lift_def]
    exact hvar_id.symm
  have h_main :=
    integral_gradInner_oneSubLap_smooth_eq_integral_preimage_smooth
      (I := I) (M := M) g φ hw_lift_mem hw_lift_eq w
  rw [h_preimage_eq] at h_main
  exact h_main

theorem integral_gradInner_oneSubLap_smooth_eq_integral_rhs_smooth_of_pairing
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_discharge : christoffelDischargeSmoothCase (I := I) (M := M) g φ v)
    (w : SmoothScalar g) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ
              (smoothToH1Compl (I := I) (M := M) g v) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((gradInnerLaplacianRhs (I := I) (M := M) g φ
                (smoothToH1Compl_mem_laplacianDomainPow_two
                  (I := I) (M := M) g v) :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have hvar_id :=
    gradInnerCLM_eq_H1ComplToLp_resolvent_smoothCase_of_discharge
      (I := I) (M := M) g φ v h_discharge
  exact integral_gradInner_oneSubLap_smooth_eq_integral_rhs_of_variational
    (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v)
    hvar_id w

theorem integral_gradInner_oneSubLap_smooth_eq_integral_rhs_of_density
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ Iterated.laplacianDomainPow (I := I) (M := M) g 2)
    (h_smooth_seq : ℕ → SmoothScalar g)
    (h_convergence_H1Compl : Tendsto
      (fun n => smoothToH1Compl (I := I) (M := M) g (h_smooth_seq n))
      atTop (𝓝 u_h))
    (h_convergence_candidate : Tendsto
      (fun n => gradInnerLaplacianRhs (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomainPow_two
          (I := I) (M := M) g (h_smooth_seq n)))
      atTop (𝓝 (gradInnerLaplacianRhs
        (I := I) (M := M) g φ hu_h)))
    (h_smooth_identity : ∀ n,
      gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two
            (I := I) (M := M) g (h_smooth_seq n)) =
        LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ
            (h_smooth_seq n)).oneSubLapClassical)
    (w : SmoothScalar g) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((gradInnerLaplacianRhs
                (I := I) (M := M) g φ hu_h :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have hvar_id :=
    gradInnerCLM_eq_H1ComplToLp_resolvent_of_smooth_approximation
      (I := I) (M := M) g φ hu_h h_smooth_seq h_convergence_H1Compl
      h_convergence_candidate h_smooth_identity
  exact integral_gradInner_oneSubLap_smooth_eq_integral_rhs_of_variational
    (I := I) (M := M) g φ hu_h hvar_id w

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_gradInner_oneSubLap_contMDiff_eq_integral_preimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (h_witness : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w x - ΔG (I := I) g ⟨_, hw⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w x *
            ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact integral_gradInner_oneSubLap_smooth_eq_integral_preimage_smooth
    (I := I) (M := M) g φ hw_lift h_witness ⟨w, hw⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_grad_inner_oneSubLap_smooth_pointwise
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (w : SmoothScalar g) :
    ∫ x, g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g v.toFun x) *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun x -
              ΔG (I := I) g ⟨(gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun,
                (gradInnerSmoothBundle (I := I) (M := M) g φ v).smooth⟩ x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have h_main :=
    integral_gradInner_oneSubLap_smooth_eq_integral_smoothCase
      (I := I) (M := M) g φ v w
  have h_LHS_coeFn :
      ((CLM.gradInnerCLM (I := I) (M := M) g φ
          (smoothToH1Compl (I := I) (M := M) g v) :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
        (gradFun (I := I) g v.toFun x)) := by
    rw [CLM.gradInnerCLM_smoothToH1Compl (I := I) (M := M) g φ v]
    exact CLM.gradInnerSmooth_coeFn (I := I) (M := M) g φ v
  have h_RHS_coeFn :
      ((LaplacianDomain.smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical :
          Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun x -
            ΔG (I := I) g ⟨(gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun,
              (gradInnerSmoothBundle (I := I) (M := M) g φ v).smooth⟩ x) := by
    have h := MemLp.coeFn_toLp
      (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical.memLp_two
    filter_upwards [h] with x hx
    change ((((gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical.memLp_two.toLp
        _ :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x) = _
    rw [hx]
    rfl
  have h_LHS_int_ae :
      (fun x : M =>
          ((CLM.gradInnerCLM (I := I) (M := M) g φ
              (smoothToH1Compl (I := I) (M := M) g v) :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => g.inner x (gradFun (I := I) g (φ : M → ℝ) x)
            (gradFun (I := I) g v.toFun x) *
          (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)) := by
    filter_upwards [h_LHS_coeFn] with x hx
    rw [hx]
  have h_RHS_int_ae :
      (fun x : M =>
          w.toFun x *
          ((LaplacianDomain.smoothToLp (I := I) (M := M) g
              (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x) =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => w.toFun x *
          ((gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun x -
            ΔG (I := I) g ⟨(gradInnerSmoothBundle (I := I) (M := M) g φ v).toFun,
              (gradInnerSmoothBundle (I := I) (M := M) g φ v).smooth⟩ x)) := by
    filter_upwards [h_RHS_coeFn] with x hx
    rw [hx]
  have h_LHS_eq :=
    integral_congr_ae h_LHS_int_ae
  have h_RHS_eq :=
    integral_congr_ae h_RHS_int_ae
  rw [← h_LHS_eq, ← h_RHS_eq]
  exact h_main

omit [NeZero (Module.finrank ℝ E)] in
theorem integral_gradInner_oneSubLap_contMDiffMap_eq_integral_preimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (h_witness : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift =
      CLM.gradInnerCLM (I := I) (M := M) g φ u_h)
    (w : C^∞⟮I, M; ℝ⟯) :
    ∫ x, ((CLM.gradInnerCLM (I := I) (M := M) g φ u_h :
              Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x *
            ((w : M → ℝ) x - ΔG (I := I) g w x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, (w : M → ℝ) x *
            ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  exact integral_gradInner_oneSubLap_smooth_eq_integral_preimage_smooth
    (I := I) (M := M) g φ hw_lift h_witness ⟨(w : M → ℝ), w.contMDiff⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem weak_oneSubLap_holds_of_image_in_laplacianDomain
    (g : SmoothRiemannianMetric I M)
    {A : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift : w_lift ∈ Operator.laplacianDomain (I := I) (M := M) g)
    (h_A_eq : LaplacianDomain.H1ComplToLp (I := I) (M := M) g w_lift = A) :
    ∀ w : SmoothScalar g,
      ∫ x, (A : M → ℝ) x * (w.toFun x - ΔG (I := I) g ⟨w.toFun, w.smooth⟩ x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, w.toFun x *
            ((Operator.laplacianDomain.preimage (I := I) (M := M) g
                ⟨w_lift, hw_lift⟩ :
                Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  intro w
  rw [← h_A_eq]
  exact integral_H1ComplToLp_oneSubLap_eq_integral_preimage_smooth
    (I := I) (M := M) g hw_lift w




end DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian

end
