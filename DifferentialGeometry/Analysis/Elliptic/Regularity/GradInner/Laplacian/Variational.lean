import DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing.Chart
import DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Pairing.LaplacianDomain
import DifferentialGeometry.Analysis.Elliptic.Regularity.Ricci.PairingCLM
import DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.Laplacian.LpIdentity

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace GradInnerLaplacianVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.GradInnerLpIdentity
open DifferentialGeometry.Analysis.Laplacian.GradInnerLaplacianRhs
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.RicciPairingCLM

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def gradInnerLapU
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  gradInnerCLM (I := I) (M := M) g φ
    (u_h - preimageLift (I := I) (M := M) g hu_h)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma gradInnerLapU_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLapU (I := I) (M := M) g φ hu_h =
      gradInnerCLM (I := I) (M := M) g φ
        (u_h - preimageLift (I := I) (M := M) g hu_h) := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerLapU_eq_sub
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLapU (I := I) (M := M) g φ hu_h =
      gradInnerCLM (I := I) (M := M) g φ u_h -
        gradInnerCLM (I := I) (M := M) g φ
          (preimageLift (I := I) (M := M) g hu_h) := by
  unfold gradInnerLapU
  rw [map_sub]

noncomputable def gradInnerLaplacianRhs
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  gradInnerCLM (I := I) (M := M) g φ u_h
    - gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
    - gradInnerLapU (I := I) (M := M) g φ hu_h
    - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
    - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)

@[simp] theorem gradInnerLaplacianRhs_def
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h =
      gradInnerCLM (I := I) (M := M) g φ u_h
        - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        - gradInnerLapU (I := I) (M := M) g φ hu_h
        - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
        - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h) := rfl

theorem gradInnerLaplacianRhs_explicit
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h =
      - gradInnerCLM (I := I) (M := M) g
            (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
        + gradInnerCLM (I := I) (M := M) g φ
            (preimageLift (I := I) (M := M) g hu_h)
        - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h
        - (2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
            (laplacianDomainPow_succ_subset_laplacianDomain
              (I := I) (M := M) g 1 hu_h) := by
  unfold gradInnerLaplacianRhs
  rw [gradInnerLapU_eq_sub]
  abel


omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem gradInnerCLM_mem_image_laplacianDomain_of_preimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    {w_lift : H1Compl (I := I) (M := M) g}
    (hw_lift_dom : w_lift ∈ laplacianDomain (I := I) (M := M) g)
    (hw_lift_eq : H1ComplToLp (I := I) (M := M) g w_lift =
      gradInnerCLM (I := I) (M := M) g φ u_h) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) :=
  ⟨w_lift, hw_lift_dom, hw_lift_eq⟩

theorem gradInnerLaplacianRhs_norm_le
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2) :
    ‖gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h‖ ≤
      ‖gradInnerCLM (I := I) (M := M) g φ u_h‖ +
      ‖gradInnerCLM (I := I) (M := M) g
        (smoothLaplacianBundle (I := I) (M := M) g φ) u_h‖ +
      ‖gradInnerLapU (I := I) (M := M) g φ hu_h‖ +
      2 * ‖ricciPairingCLM (I := I) (M := M) g φ u_h‖ +
      2 * ‖hessPairingLpOnLapDom (I := I) (M := M) g φ
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)‖ := by
  unfold gradInnerLaplacianRhs
  have hstep1 := norm_sub_le
    (gradInnerCLM (I := I) (M := M) g φ u_h
      - gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
      - gradInnerLapU (I := I) (M := M) g φ hu_h
      - (2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h)
    ((2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
      (laplacianDomainPow_succ_subset_laplacianDomain (I := I) (M := M) g 1 hu_h))
  have hstep2 := norm_sub_le
    (gradInnerCLM (I := I) (M := M) g φ u_h
      - gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h
      - gradInnerLapU (I := I) (M := M) g φ hu_h)
    ((2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h)
  have hstep3 := norm_sub_le
    (gradInnerCLM (I := I) (M := M) g φ u_h
      - gradInnerCLM (I := I) (M := M) g
          (smoothLaplacianBundle (I := I) (M := M) g φ) u_h)
    (gradInnerLapU (I := I) (M := M) g φ hu_h)
  have hstep4 := norm_sub_le (gradInnerCLM (I := I) (M := M) g φ u_h)
    (gradInnerCLM (I := I) (M := M) g
      (smoothLaplacianBundle (I := I) (M := M) g φ) u_h)
  have h_smul_ricci :
      ‖(2 : ℝ) • ricciPairingCLM (I := I) (M := M) g φ u_h‖ =
      2 * ‖ricciPairingCLM (I := I) (M := M) g φ u_h‖ := by
    rw [norm_smul]; simp
  have h_smul_hess :
      ‖(2 : ℝ) • hessPairingLpOnLapDom (I := I) (M := M) g φ
          (laplacianDomainPow_succ_subset_laplacianDomain
            (I := I) (M := M) g 1 hu_h)‖ =
      2 * ‖hessPairingLpOnLapDom (I := I) (M := M) g φ
        (laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1 hu_h)‖ := by
    rw [norm_smul]; simp
  linarith [hstep1, hstep2, hstep3, hstep4, h_smul_ricci, h_smul_hess]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma gradInnerCLM_smoothToH1Compl_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (gradInnerSmoothBundle (I := I) (M := M) g φ v) := by
  rw [gradInnerCLM_smoothToH1Compl]
  exact gradInnerSmooth_eq_smoothToLp_bundle (I := I) (M := M) g φ v

omit [NeZero (Module.finrank ℝ E)] in
lemma ricciPairingCLM_smoothToH1Compl_eq_smoothToLp
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ricciPairingCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      smoothToLp (I := I) (M := M) g
        (smoothRicciPairingBundle (I := I) (M := M) g φ v) := by
  rw [ricciPairingCLM_smoothToH1Compl]
  rfl

noncomputable def smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    H1Compl (I := I) (M := M) g :=
  smoothToH1Compl (I := I) (M := M) g
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothGradInnerPreimage_mem_laplacianDomain
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothGradInnerPreimage (I := I) (M := M) g φ v ∈
      laplacianDomain (I := I) (M := M) g := by
  unfold smoothGradInnerPreimage
  exact smoothToH1Compl_mem_laplacianDomain
    (I := I) (M := M)
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem H1ComplToLp_smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    H1ComplToLp (I := I) (M := M) g
        (smoothGradInnerPreimage (I := I) (M := M) g φ v) =
      gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) := by
  unfold smoothGradInnerPreimage
  rw [H1ComplToLp_smoothToH1Compl]
  rw [gradInnerCLM_smoothToH1Compl_eq_smoothToLp]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_eq_H1ComplToLp_smoothGradInnerPreimage
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (smoothGradInnerPreimage (I := I) (M := M) g φ v) := by
  rw [H1ComplToLp_smoothGradInnerPreimage]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_laplacianDomain_preimage_gradInnerCLM_smoothToH1Compl
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ∃ w_lift : H1Compl (I := I) (M := M) g,
      w_lift ∈ laplacianDomain (I := I) (M := M) g ∧
      H1ComplToLp (I := I) (M := M) g w_lift =
        gradInnerCLM (I := I) (M := M) g φ
          (smoothToH1Compl (I := I) (M := M) g v) := by
  refine ⟨smoothGradInnerPreimage (I := I) (M := M) g φ v, ?_, ?_⟩
  · exact smoothGradInnerPreimage_mem_laplacianDomain (I := I) (M := M) g φ v
  · exact H1ComplToLp_smoothGradInnerPreimage (I := I) (M := M) g φ v

theorem gradInnerCLM_eq_H1ComplToLp_resolvent_of_variational
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯)
    {u_h : H1Compl (I := I) (M := M) g}
    (hu_h : u_h ∈ laplacianDomainPow (I := I) (M := M) g 2)
    (hvar_id :
      gradInnerCLM (I := I) (M := M) g φ u_h =
        H1ComplToLp (I := I) (M := M) g
          (Laplacian.resolvent (I := I) (M := M) g
            (gradInnerLaplacianRhs
              (I := I) (M := M) g φ hu_h))) :
    gradInnerCLM (I := I) (M := M) g φ u_h ∈
      Set.image (H1ComplToLp (I := I) (M := M) g)
        (laplacianDomain (I := I) (M := M) g : Set (H1Compl g)) := by
  classical
  refine ⟨Laplacian.resolvent (I := I) (M := M) g
    (gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h),
    ?_, hvar_id.symm⟩
  exact (laplacianDomain_mem_iff (I := I) (M := M) g).mpr
    ⟨gradInnerLaplacianRhs (I := I) (M := M) g φ hu_h, rfl⟩

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothGradInnerPreimage_eq_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    smoothGradInnerPreimage (I := I) (M := M) g φ v =
      Laplacian.resolvent (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) := by
  unfold smoothGradInnerPreimage
  exact smoothToH1Compl_eq_resolvent_oneSubLap (I := I) (M := M)
    (gradInnerSmoothBundle (I := I) (M := M) g φ v)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (Laplacian.resolvent (I := I) (M := M) g
          (smoothToLp (I := I) (M := M) g
            (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical)) := by
  rw [gradInnerCLM_eq_H1ComplToLp_smoothGradInnerPreimage]
  rw [smoothGradInnerPreimage_eq_resolvent]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradInnerCLM_smoothToH1Compl_eq_resolventL2
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      resolventL2 (I := I) (M := M) g
        (smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) := by
  rw [gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem hessPairingChart_polar
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    4 * hessPairingChart (I := I) g φ v b =
      chartHessFrobeniusSq (I := I) g (fun x : M => φ x + v x) b -
        chartHessFrobeniusSq (I := I) g (fun x : M => φ x - v x) b := by
  rw [hessPairingChart_def]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartHessFrobeniusSq_polar_eq_hessPairing
    (g : SmoothRiemannianMetric I M) (φ v : C^∞⟮I, M; ℝ⟯) (b : M) :
    chartHessFrobeniusSq (I := I) g (fun x : M => φ x + v x) b -
        chartHessFrobeniusSq (I := I) g (fun x : M => φ x - v x) b =
      4 * hessPairingChart (I := I) g φ v b :=
  (hessPairingChart_polar (I := I) (M := M) g φ v b).symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem g_inner_polar
    (g : SmoothRiemannianMetric I M) (b : M) (u w : TangentSpace I b) :
    g.inner b (u + w) (u + w) - g.inner b (u - w) (u - w) =
      4 * g.inner b u w := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I b) :=
    LinearMap.mk₂ ℝ (fun v w => g.inner b v w)
      (fun v₁ v₂ w => by simp)
      (fun c v w => by simp)
      (fun v w₁ w₂ => by simp)
      (fun c v w => by simp)
  have hsymm : B.IsSymm := ⟨fun v w => g.symm b v w⟩
  have h₁ := LinearMap.BilinForm.IsSymm.polarization (B := B) u w hsymm
  have h₂ := LinearMap.BilinForm.IsSymm.polarization (B := B) u (-w) hsymm
  have h₂' : -B u w =
      (B (u - w) (u - w) - B u u - B w w) / 2 := by
    simpa only [sub_eq_add_neg, map_add, map_neg, neg_neg, add_apply,
      LinearMap.neg_apply] using h₂
  have hplus : B (u + w) (u + w) =
      2 * B u w + B u u + B w w := by
    nlinarith [h₁]
  have hminus : B (u - w) (u - w) =
      -2 * B u w + B u u + B w w := by
    nlinarith [h₂']
  change B (u + w) (u + w) - B (u - w) (u - w) = 4 * B u w
  rw [hplus, hminus]
  ring

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_polar
    (g : SmoothRiemannianMetric I M) (b : M) (u w : TangentSpace I b) :
    ricciTensor (I := I) g b (u + w) (u + w) -
        ricciTensor (I := I) g b (u - w) (u - w) =
      4 * ricciTensor (I := I) g b u w := by
  let B : LinearMap.BilinForm ℝ (TangentSpace I b) :=
    LinearMap.mk₂ ℝ (fun v w => ricciTensor (I := I) g b v w)
      (fun v₁ v₂ w => by simp)
      (fun c v w => by simp)
      (fun v w₁ w₂ => by simp)
      (fun c v w => by simp)
  have hsymm : B.IsSymm := ⟨fun v w => ricciTensor_symm (I := I) g b v w⟩
  have h₁ := LinearMap.BilinForm.IsSymm.polarization (B := B) u w hsymm
  have h₂ := LinearMap.BilinForm.IsSymm.polarization (B := B) u (-w) hsymm
  have h₂' : -B u w =
      (B (u - w) (u - w) - B u u - B w w) / 2 := by
    simpa only [sub_eq_add_neg, map_add, map_neg, neg_neg, add_apply,
      LinearMap.neg_apply] using h₂
  have hplus : B (u + w) (u + w) =
      2 * B u w + B u u + B w w := by
    nlinarith [h₁]
  have hminus : B (u - w) (u - w) =
      -2 * B u w + B u u + B w w := by
    nlinarith [h₂']
  change B (u + w) (u + w) - B (u - w) (u - w) = 4 * B u w
  rw [hplus, hminus]
  ring

theorem gradInnerCLM_smoothToH1Compl_eq_resolvent_of_rhs_identification
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_identify :
      gradInnerLaplacianRhs (I := I) (M := M) g φ
          (smoothToH1Compl_mem_laplacianDomainPow_two (I := I) (M := M) g v) =
        smoothToLp (I := I) (M := M) g
          (gradInnerSmoothBundle (I := I) (M := M) g φ v).oneSubLapClassical) :
    gradInnerCLM (I := I) (M := M) g φ
        (smoothToH1Compl (I := I) (M := M) g v) =
      H1ComplToLp (I := I) (M := M) g
        (Laplacian.resolvent (I := I) (M := M) g
          (gradInnerLaplacianRhs (I := I) (M := M) g φ
            (smoothToH1Compl_mem_laplacianDomainPow_two
              (I := I) (M := M) g v))) := by
  rw [gradInnerCLM_smoothToH1Compl_eq_H1ComplToLp_resolvent]
  rw [h_identify]

end GradInnerLaplacianVariational
end Laplacian
end Analysis
end DifferentialGeometry

end
