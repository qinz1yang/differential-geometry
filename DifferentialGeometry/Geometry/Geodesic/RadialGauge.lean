module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Extension.LinearTangent
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.CorrectionContraction

@[expose] public section

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Geodesic




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative

section RadialCurve

omit [NeZero (Module.finrank ℝ E)] in
theorem radialCurve_contMDiffOn_two (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2
      (fun s : ℝ => (expMap (I := I) g p (s • v) : M))
      {s : ℝ | ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} := by
  rw [ContMDiffOn]
  intro t₀ ht₀
  exact (GaussLemma.radialCurve_contMDiffAt2 (I := I) g p (v : E) t₀ ht₀).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem radialCurve_contMDiffOn_two_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : ‖(v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 2
      (fun s : ℝ => (expMap (I := I) g p (s • v) : M)) (Set.Icc (0 : ℝ) 1) := by
  refine (radialCurve_contMDiffOn_two (I := I) g p v).mono ?_
  intro s hs
  have hs_norm : ‖s • (v : E)‖ ≤ ‖(v : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    exact (mul_le_mul_of_nonneg_right habs (norm_nonneg (v : E))).trans_eq (one_mul _)
  exact lt_of_le_of_lt hs_norm hv

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem radialCurve_zero (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    expMap (I := I) g p ((0 : ℝ) • v) = p := by
  simpa using expMap_zero (I := I) g p

omit [NeZero (Module.finrank ℝ E)] in
theorem radialCurve_velocity (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => (expMap (I := I) g p (s • v) : M)) 0 (1 : ℝ) = v := by
  change mfderiv 𝓘(ℝ, ℝ) I
      (fun u : ℝ => expMap (I := I) g p
        (show TangentSpace I p from u • (v : E))) 0 (1 : ℝ) =
    (show TangentSpace I p from (v : E))
  exact GaussLemma.radialCurve_launch_velocity (I := I) g p (v : E)

omit [NeZero (Module.finrank ℝ E)] in
theorem radial_curve_hasGeodesicEquationAt (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : ‖(v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasGeodesicEquationAt (I := I) g (fun s : ℝ => (expMap (I := I) g p (s • v) : M)) t := by
  change HasGeodesicEquationAt (I := I) g
    (fun u : ℝ => expMap (I := I) g p
      (show TangentSpace I p from u • (v : E))) t
  exact GaussLemma.radial_geo_at (I := I) g p (v : E) hv t ht

def radialRadius (g : SmoothRiemannianMetric I M) (p : M) : ℝ :=
  GaussLemma.expMapC2Radius (I := I) g p / 2

omit [NeZero (Module.finrank ℝ E)] in
lemma radialRadius_pos (g : SmoothRiemannianMetric I M) (p : M) :
    0 < radialRadius (I := I) g p := by
  rw [radialRadius]
  exact div_pos (GaussLemma.expMapC2Radius_pos (I := I) g p) (by norm_num)

omit [NeZero (Module.finrank ℝ E)] in
lemma norm_smul_lt_expMapC2Radius_of_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 2) :
    ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
  have hnorm : ‖s • (v : E)‖ ≤ 2 * ‖(v : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |s| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg (v : E))
  have hlt : 2 * ‖(v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
    rw [radialRadius] at hv
    linarith
  exact lt_of_le_of_lt hnorm hlt

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_mem_chartAt_source_of_lt_radialRadius (g : SmoothRiemannianMetric I M)
    (p : M) {v : TangentSpace I p} (hv : ‖(v : E)‖ < radialRadius (I := I) g p)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 2) :
    expMap (I := I) g p (s • v) ∈ (chartAt H p).source := by
  have hsv : ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p :=
    norm_smul_lt_expMapC2Radius_of_lt_radialRadius (I := I) g p hv hs
  have hsrcE : s • (v : E) ∈ (expMapDiffeo (I := I) g p).source :=
    GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hsv
  have hmap : expMapDiffeo (I := I) g p (s • (v : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • v) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  exact exp_target_sub_chart (I := I) g p hmem

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_mem_chartAt_source_of_norm_lt (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} {s : ℝ}
    (hs : ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p) :
    expMap (I := I) g p (s • v) ∈ (chartAt H p).source := by
  have hsrcE : s • (v : E) ∈ (expMapDiffeo (I := I) g p).source :=
    GaussLemma.mem_expMapDiffeo_source_of_norm_lt_radius (I := I) g p hs
  have hmap : expMapDiffeo (I := I) g p (s • (v : E)) ∈ (expMapDiffeo (I := I) g p).target :=
    (expMapDiffeo (I := I) g p).map_source hsrcE
  have hmem : expMap (I := I) g p (s • v) ∈ (expMapDiffeo (I := I) g p).target := by
    rwa [expMapDiffeo_apply_eq (I := I) g p hsrcE] at hmap
  exact exp_target_sub_chart (I := I) g p hmem

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_chartCurve_contDiffOn (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} :
    ContDiffOn ℝ 2 (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v)))
      {s : ℝ | ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} := by
  have h_comp_mdiff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2
      ((extChartAt I p) ∘ (fun s : ℝ => expMap (I := I) g p (s • v)))
      {s : ℝ | ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) 2 (extChartAt I p) (chartAt H p).source :=
      (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).of_le
        (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hmaps : MapsTo (fun s : ℝ => expMap (I := I) g p (s • v))
        {s : ℝ | ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} (chartAt H p).source :=
      fun s hs => radialCurve_mem_chartAt_source_of_norm_lt (I := I) g p hs
    exact hφ.comp (radialCurve_contMDiffOn_two (I := I) g p v) hmaps
  have hfun : (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • v))) =
      ((extChartAt I p) ∘ (fun s : ℝ => expMap (I := I) g p (s • v))) := rfl
  rw [hfun]
  exact contMDiffOn_iff_contDiffOn.mp h_comp_mdiff

omit [NeZero (Module.finrank ℝ E)] in
lemma radialCurve_domain_isOpen (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) :
    IsOpen {s : ℝ | ‖s • (v : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} :=
  (isOpen_Iio.preimage (continuous_norm.comp (continuous_id.smul continuous_const)))

end RadialCurve

variable [T2Space M]



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] [T2Space M] [T2Space (TangentBundle I M)] in
private lemma trivToE_self_eq (x : M) (v : TangentSpace I x) :
    trivToE (I := I) x x v = (v : E) := by
  rw [trivToE]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := x) (b := x) (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

omit [NeZero (Module.finrank ℝ E)] in
omit [T2Space M] in
lemma radialCurve_chartCurve_deriv_zero (g : SmoothRiemannianMetric I M) (p : M)
    (X : TangentSpace I p) :
    deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X))) 0 = (X : E) := by
  classical
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  have hγ0 : γ 0 = p := by simpa [hγ] using (radialCurve_zero (I := I) g p X)
  have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [hγ]
    exact radialCurve_velocity (I := I) g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    rw [hγ]
    have h0 : ‖(0 : ℝ) • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact GaussLemma.expMapC2Radius_pos (I := I) g p
    exact GaussLemma.radialCurve_contMDiffAt2 (I := I) g p (X : E) 0 h0
  have hsrc : γ 0 ∈ (chartAt H p).source := by
    rw [hγ0]
    exact mem_chart_source H p
  have hbridge := chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
    (I := I) (M := M) (hγ2.mdifferentiableAt (by decide)) p hsrc
  have hchart : trivToE (I := I) p (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      deriv (chartCurve (I := I) p γ) 0 := by
    change trivToE (I := I) p (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      deriv (chartCurve (I := I) p γ) 0 at hbridge
    exact hbridge
  rw [hγ]
  rw [← hchart]
  rw [hvel]
  rw [hγ0]
  exact trivToE_self_eq (I := I) p X

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartChristoffelContraction_constArg_contDiffOn (g : SmoothRiemannianMetric I M)
    (α : M) (a : E) :
    ContDiffOn ℝ 1
      (fun z : E × E => chartChristoffelContraction (I := I) g α a z.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
  classical
  unfold chartChristoffelContraction
  refine ContDiffOn.sum (fun k _ => ?_)
  have hscalar : ContDiffOn ℝ 1
      (fun z : E × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z.1 *
            chartCoord (E := E) i a * chartCoord (E := E) j z.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
    refine ContDiffOn.sum (fun i _ => ?_)
    refine ContDiffOn.sum (fun j _ => ?_)
    have hΓ : ContDiffOn ℝ 1
        (fun z : E × E => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
      have hbase : ContDiffOn ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k)
          (interior (extChartAt I α).target) :=
        chartChristoffel_contDiffOn_interior (I := I) g α i j k
      have hfst : ContDiff ℝ 1 (Prod.fst : E × E → E) :=
        contDiff_fst.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
      have hmapsto : MapsTo (Prod.fst : E × E → E)
          ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
          (interior (extChartAt I α).target) := fun _ hp => hp.1
      exact (hbase.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))).comp hfst.contDiffOn hmapsto
    have hconst : ContDiffOn ℝ 1
        (fun _ : E × E => chartCoord (E := E) i a)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
      contDiffOn_const
    have hCLM_j : ContDiff ℝ 1 (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff.of_le
        (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hsnd : ContDiff ℝ 1 (Prod.snd : E × E → E) :=
      contDiff_snd.of_le (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hcj : ContDiffOn ℝ 1
        (fun z : E × E => chartCoord (E := E) j z.2)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
      (hCLM_j.comp hsnd).contDiffOn
    exact (hΓ.mul hconst).mul hcj
  have hconstk : ContDiffOn ℝ 1
      (fun _ : E × E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_const
  exact hscalar.smul hconstk

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma deriv_chartContraction_constArg_along (g : SmoothRiemannianMetric I M) (p : M)
    {x s : ℝ → E} {e xu su : E} {x₀ : E}
    (hx₀ : x₀ ∈ interior (extChartAt I p).target)
    (hx₀eq : x 0 = x₀) (hx : HasDerivAt x xu 0) (hs : HasDerivAt s su 0) :
    deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p e (s t) (x t)) 0 =
      (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p e (s 0) y) x₀) xu +
      chartChristoffelContraction (I := I) g p e su x₀ := by
  classical
  set H : E × E → E := fun z => chartChristoffelContraction (I := I) g p e z.2 z.1 with hH
  have hcd : ContDiffOn ℝ 1 H ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) := by
    simpa [hH] using chartChristoffelContraction_constArg_contDiffOn (I := I) g p e
  have hmem : (x₀, s 0) ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) :=
    ⟨hx₀, Set.mem_univ _⟩
  have hopen : IsOpen ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
    isOpen_interior.prod isOpen_univ
  have hdOn : DifferentiableOn ℝ H
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
    hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hHd : HasFDerivAt H (fderiv ℝ H (x₀, s 0)) (x₀, s 0) :=
    ((hdOn (x₀, s 0) hmem).differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt
  let f : ℝ → E × E := fun t => (x t, s t)
  have hxys : HasDerivAt f (xu, su) 0 := by
    simpa [f] using (hx.prodMk hs)
  have hHd' : HasFDerivAt H (fderiv ℝ H (x₀, s 0)) (f 0) := by
    simpa [f, hx₀eq] using hHd
  have hcompF : HasFDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H (x₀, s 0)).comp (ContinuousLinearMap.toSpanSingleton ℝ (xu, su))) 0 :=
    hHd'.comp 0 hxys.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H (x₀, s 0)) (xu, su)) 0 := by
    simpa using hcompF.hasDerivAt
  have hfun : (fun t : ℝ => chartChristoffelContraction (I := I) g p e (s t) (x t)) =
      fun t : ℝ => H (f t) := by
    funext t
    rfl
  rw [hfun]
  rw [hcomp.deriv]
  have hu : (fderiv ℝ H (x₀, s 0)) (xu, 0) =
      (fderiv ℝ (fun y : E => H (y, s 0)) x₀) xu := by
    have hι : HasFDerivAt (fun y : E => (y, s 0))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) x₀ := by
      have h1 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x₀ :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt
      have h2 : HasFDerivAt (fun _ : E => s 0) (0 : E →L[ℝ] E) x₀ :=
        hasFDerivAt_const (c := s 0) (x := x₀)
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun y : E => H (y, s 0)) x₀ =
        (fderiv ℝ H (x₀, s 0)).comp (fderiv ℝ (fun y : E => (y, s 0)) x₀) := by
      have h1 : DifferentiableAt ℝ H (x₀, s 0) := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun y : E => (y, s 0)) x₀ := hι.differentiableAt
      rw [← fderiv_comp (x := x₀) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun y : E => (y, s 0)) x₀ xu = (xu, 0) := by
      simpa using congrArg (fun L : E →L[ℝ] E × E => L xu) hι.fderiv
    rw [hιd]
  have hslice : (fderiv ℝ H (x₀, s 0)) (0, su) =
      fderiv ℝ (fun w : E => H (x₀, w)) (s 0) su := by
    have hι : HasFDerivAt (fun w : E => (x₀, w)) ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) (s 0) := by
      have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) (s 0) :=
        hasFDerivAt_const (c := x₀) (x := s 0)
      have h2 : HasFDerivAt (fun w : E => w) (ContinuousLinearMap.id ℝ E) (s 0) :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun w : E => H (x₀, w)) (s 0) =
        (fderiv ℝ H (x₀, s 0)).comp (fderiv ℝ (fun w : E => (x₀, w)) (s 0)) := by
      have h1 : DifferentiableAt ℝ H (x₀, s 0) := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun w : E => (x₀, w)) (s 0) := hι.differentiableAt
      rw [← fderiv_comp (x := s 0) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun w : E => (x₀, w)) (s 0) su = (0, su) := by
      simpa using congrArg (fun L : E →L[ℝ] E × E => L su) hι.fderiv
    rw [hιd]
  have hv : (fderiv ℝ H (x₀, s 0)) (0, su) =
      chartChristoffelContraction (I := I) g p e su x₀ := by
    rw [hslice]
    have hlin : (fun w : E => H (x₀, w)) = ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p e x₀ := by
      funext w
      rfl
    rw [hlin]
    have hld : fderiv ℝ (ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p e x₀) (s 0) =
        ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p e x₀ :=
      (ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p e x₀).hasFDerivAt.fderiv
    rw [hld]
    exact ParallelTransport.chartChristoffelContractionRightCLM_apply (I := I) g p e x₀ su
  have hsplit : (fderiv ℝ H (x₀, s 0)) (xu, su) =
      (fderiv ℝ H (x₀, s 0)) (xu, 0) + (fderiv ℝ H (x₀, s 0)) (0, su) := by
    have hlin1 : (xu, su) = (xu, 0) + (0, su) := by ext <;> simp
    rw [hlin1]
    exact map_add (fderiv ℝ H (x₀, s 0)) (xu, 0) (0, su)
  rw [hsplit, hu, hv]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartChristoffelContraction_joint_contDiffOn (g : SmoothRiemannianMetric I M)
    (α : M) :
    ContDiffOn ℝ 1
      (fun z : E × E × E => chartChristoffelContraction (I := I) g α z.2.1 z.2.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
  classical
  have hle : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞))
  have hfst : ContDiff ℝ 1 (fun z : E × E × E => z.1) :=
    (contDiff_fst (𝕜 := ℝ) (E := E) (F := E × E)).of_le hle
  have hproj21 : ContDiff ℝ 1 (fun z : E × E × E => z.2.1) := by
    have h1 : ContDiff ℝ ∞ (Prod.snd : E × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E × E)
    have h2 : ContDiff ℝ ∞ (Prod.fst : E × E → E) :=
      contDiff_fst (𝕜 := ℝ) (E := E) (F := E)
    exact (h2.comp h1).of_le hle
  have hproj22 : ContDiff ℝ 1 (fun z : E × E × E => z.2.2) := by
    have h1 : ContDiff ℝ ∞ (Prod.snd : E × (E × E) → E × E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E × E)
    have h2 : ContDiff ℝ ∞ (Prod.snd : E × E → E) :=
      contDiff_snd (𝕜 := ℝ) (E := E) (F := E)
    exact (h2.comp h1).of_le hle
  unfold chartChristoffelContraction
  refine ContDiffOn.sum (fun k _ => ?_)
  have hscalar : ContDiffOn ℝ 1
      (fun z : E × E × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z.1 *
            chartCoord (E := E) i z.2.1 * chartCoord (E := E) j z.2.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    refine ContDiffOn.sum (fun i _ => ?_)
    refine ContDiffOn.sum (fun j _ => ?_)
    have hΓ : ContDiffOn ℝ 1
        (fun z : E × E × E => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
      have hbase : ContDiffOn ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k)
          (interior (extChartAt I α).target) :=
        chartChristoffel_contDiffOn_interior (I := I) g α i j k
      have hmapsto : MapsTo (fun z : E × E × E => z.1)
          ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E))
          (interior (extChartAt I α).target) := fun _ hp => hp.1
      exact (hbase.of_le hle).comp hfst.contDiffOn hmapsto
    have hCLM_i : ContDiff ℝ 1 (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap) :=
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff.of_le hle
    have hCLM_j : ContDiff ℝ 1 (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff.of_le hle
    have hvi : ContDiffOn ℝ 1
        (fun z : E × E × E => chartCoord (E := E) i z.2.1)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      (hCLM_i.comp hproj21).contDiffOn
    have hwj : ContDiffOn ℝ 1
        (fun z : E × E × E => chartCoord (E := E) j z.2.2)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      (hCLM_j.comp hproj22).contDiffOn
    exact (hΓ.mul hvi).mul hwj
  have hconstk : ContDiffOn ℝ 1
      (fun _ : E × E × E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_const
  exact hscalar.smul hconstk

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma deriv_chartChristoffelContraction_along (g : SmoothRiemannianMetric I M) (p : M)
    {x u s : ℝ → E} {u0 xu xuu su : E} {x₀ : E}
    (hx₀ : x₀ ∈ interior (extChartAt I p).target)
    (hx₀eq : x 0 = x₀) (hu0 : u 0 = u0)
    (hx : HasDerivAt x xu 0) (hu : HasDerivAt u xuu 0) (hs : HasDerivAt s su 0) :
    deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (s t) (x t)) 0 =
      (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p u0 (s 0) y) x₀) xu +
      chartChristoffelContraction (I := I) g p xuu (s 0) x₀ +
      chartChristoffelContraction (I := I) g p u0 su x₀ := by
  classical
  set H : E × E × E → E := fun z => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1 with hH
  set P : E × E × E := (x₀, (u0, s 0)) with hP
  have hcd : ContDiffOn ℝ 1 H
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) := by
    simpa [hH] using chartChristoffelContraction_joint_contDiffOn (I := I) g p
  have hmem : P ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E) := by
    rw [hP]
    exact ⟨hx₀, Set.mem_univ _, Set.mem_univ _⟩
  have hopen : IsOpen ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    isOpen_interior.prod (isOpen_univ.prod isOpen_univ)
  have hdOn : DifferentiableOn ℝ H
      ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
    hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hHd : HasFDerivAt H (fderiv ℝ H P) P :=
    ((hdOn P hmem).differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt
  let f : ℝ → E × E × E := fun t => (x t, (u t, s t))
  have hf : HasDerivAt f (xu, (xuu, su)) 0 := by
    simpa [f] using (hx.prodMk (hu.prodMk hs))
  have hHd' : HasFDerivAt H (fderiv ℝ H P) (f 0) := by
    simpa [f, hP, hx₀eq, hu0] using hHd
  have hcompF : HasFDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H P).comp (ContinuousLinearMap.toSpanSingleton ℝ (xu, (xuu, su)))) 0 :=
    hHd'.comp 0 hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => H (f t))
      ((fderiv ℝ H P) (xu, (xuu, su))) 0 := by
    simpa using hcompF.hasDerivAt
  have hfun : (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (s t) (x t)) =
      fun t : ℝ => H (f t) := by
    funext t
    rfl
  rw [hfun]
  rw [hcomp.deriv]
  have hs1 : (fderiv ℝ H P) (xu, 0, 0) =
      (fderiv ℝ (fun y : E => H (y, (u0, s 0))) x₀) xu := by
    have hι : HasFDerivAt (fun y : E => (y, (u0, s 0)))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E × E)) x₀ := by
      have h1 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) x₀ :=
        (ContinuousLinearMap.id ℝ E).hasFDerivAt
      have h2 : HasFDerivAt (fun _ : E => (u0, s 0)) (0 : E →L[ℝ] E × E) x₀ :=
        hasFDerivAt_const (c := (u0, s 0)) (x := x₀)
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun y : E => H (y, (u0, s 0))) x₀ =
        (fderiv ℝ H P).comp (fderiv ℝ (fun y : E => (y, (u0, s 0))) x₀) := by
      have h1 : DifferentiableAt ℝ H P := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun y : E => (y, (u0, s 0))) x₀ := hι.differentiableAt
      rw [← fderiv_comp (x := x₀) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun y : E => (y, (u0, s 0))) x₀ xu = (xu, (0, 0)) := by
      have h := congrArg (fun L : E →L[ℝ] E × (E × E) => L xu) hι.fderiv
      change fderiv ℝ (fun y : E => (y, (u0, s 0))) x₀ xu = (xu, (0, 0)) at h
      exact h
    rw [hιd]
  have hs2slice : (fderiv ℝ H P) (0, xuu, 0) =
      fderiv ℝ (fun v : E => H (x₀, (v, s 0))) u0 xuu := by
    have hι : HasFDerivAt (fun v : E => (x₀, (v, s 0)))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))) u0 := by
      have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) u0 :=
        hasFDerivAt_const (c := x₀) (x := u0)
      have h2 : HasFDerivAt (fun v : E => (v, s 0)) ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) u0 := by
        have h2a : HasFDerivAt (fun v : E => v) (ContinuousLinearMap.id ℝ E) u0 :=
          (ContinuousLinearMap.id ℝ E).hasFDerivAt
        have h2b : HasFDerivAt (fun _ : E => s 0) (0 : E →L[ℝ] E) u0 :=
          hasFDerivAt_const (c := s 0) (x := u0)
        exact h2a.prodMk h2b
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun v : E => H (x₀, (v, s 0))) u0 =
        (fderiv ℝ H P).comp (fderiv ℝ (fun v : E => (x₀, (v, s 0))) u0) := by
      have h1 : DifferentiableAt ℝ H P := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun v : E => (x₀, (v, s 0))) u0 := hι.differentiableAt
      rw [← fderiv_comp (x := u0) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun v : E => (x₀, (v, s 0))) u0 xuu = (0, (xuu, 0)) := by
      simpa using congrArg (fun L : E →L[ℝ] E × (E × E) => L xuu) hι.fderiv
    rw [hιd]
  have hs2 : (fderiv ℝ H P) (0, xuu, 0) =
      chartChristoffelContraction (I := I) g p xuu (s 0) x₀ := by
    rw [hs2slice]
    have hlin : (fun v : E => H (x₀, (v, s 0))) =
        ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀ := by
      funext v
      rw [hH]
      change chartChristoffelContraction (I := I) g p v (s 0) x₀ = _
      rw [ParallelTransport.chartChristoffelContractionRightCLM_apply]
      exact (chartChristoffelContraction_symm (I := I) g p v (s 0) x₀)
    rw [hlin]
    have hld : fderiv ℝ (ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀) u0 =
        ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀ :=
      (ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p (s 0) x₀).hasFDerivAt.fderiv
    rw [hld]
    rw [ParallelTransport.chartChristoffelContractionRightCLM_apply]
    exact (chartChristoffelContraction_symm (I := I) g p xuu (s 0) x₀).symm
  have hs3slice : (fderiv ℝ H P) (0, 0, su) =
      fderiv ℝ (fun w : E => H (x₀, (u0, w))) (s 0) su := by
    have hι : HasFDerivAt (fun w : E => (x₀, (u0, w)))
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))) (s 0) := by
      have h1 : HasFDerivAt (fun _ : E => x₀) (0 : E →L[ℝ] E) (s 0) :=
        hasFDerivAt_const (c := x₀) (x := s 0)
      have h2 : HasFDerivAt (fun w : E => (u0, w)) ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) (s 0) := by
        have h2a : HasFDerivAt (fun _ : E => u0) (0 : E →L[ℝ] E) (s 0) :=
          hasFDerivAt_const (c := u0) (x := s 0)
        have h2b : HasFDerivAt (fun w : E => w) (ContinuousLinearMap.id ℝ E) (s 0) :=
          (ContinuousLinearMap.id ℝ E).hasFDerivAt
        exact h2a.prodMk h2b
      exact h1.prodMk h2
    have hfc : fderiv ℝ (fun w : E => H (x₀, (u0, w))) (s 0) =
        (fderiv ℝ H P).comp (fderiv ℝ (fun w : E => (x₀, (u0, w))) (s 0)) := by
      have h1 : DifferentiableAt ℝ H P := hHd.differentiableAt
      have h2 : DifferentiableAt ℝ (fun w : E => (x₀, (u0, w))) (s 0) := hι.differentiableAt
      rw [← fderiv_comp (x := s 0) h1 h2]
      rfl
    rw [hfc]
    rw [ContinuousLinearMap.comp_apply]
    have hιd : fderiv ℝ (fun w : E => (x₀, (u0, w))) (s 0) su = (0, (0, su)) := by
      simpa using congrArg (fun L : E →L[ℝ] E × (E × E) => L su) hι.fderiv
    rw [hιd]
  have hs3 : (fderiv ℝ H P) (0, 0, su) =
      chartChristoffelContraction (I := I) g p u0 su x₀ := by
    rw [hs3slice]
    have hlin : (fun w : E => H (x₀, (u0, w))) = ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p u0 x₀ := by
      funext w
      rfl
    rw [hlin]
    have hld : fderiv ℝ (ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p u0 x₀) (s 0) =
        ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p u0 x₀ :=
      (ParallelTransport.chartChristoffelContractionRightCLM (I := I) g p u0 x₀).hasFDerivAt.fderiv
    rw [hld]
    rw [ParallelTransport.chartChristoffelContractionRightCLM_apply]
  have hsplit : (fderiv ℝ H P) (xu, (xuu, su)) =
      (fderiv ℝ H P) (xu, 0, 0) + (fderiv ℝ H P) (0, xuu, 0) +
        (fderiv ℝ H P) (0, 0, su) := by
    have hsum : (xu, (xuu, su)) = (xu, (0, 0)) + (0, (xuu, 0)) + (0, (0, su)) := by
      simp
    rw [hsum]
    rw [map_add, map_add]
  rw [hsplit, hs1, hs2, hs3]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [T2Space M] [T2Space (TangentBundle I M)] in
private lemma chartE_contDiffOn2 (p : M)
    (σ : Π y : M, TangentSpace I y)
    (hσ : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞) (T% σ) p) :
    ∃ U : Set E, U ∈ 𝓝 (extChartAt I p p) ∧
      ContDiffOn ℝ 2 (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) U := by
  classical
  have hσ2 : ContMDiffAt I I.tangent 2 (T% σ) p := by
    simpa using (hσ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
  have hsrc : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  have hchart2 : ContMDiffAt I 𝓘(ℝ, E) 2 (chartESectionRepr (I := I) p σ) p :=
    (contMDiffAt_section_iff_chartE I p σ hsrc).mp hσ2
  have hsymmAt : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I p).symm (extChartAt I p p) := by
    have hsrc' : (extChartAt I p p) ∈ (extChartAt I p).target :=
      (extChartAt I p).map_source (by rw [extChartAt_source]; exact mem_chart_source H p)
    have htarget_nhd : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
      (OpenPartialHomeomorph.isOpen_extend_target (I := I) (f := chartAt H p)).mem_nhds hsrc'
    exact (contMDiffOn_extChartAt_symm (I := I) (n := 2) (x := p)).contMDiffAt htarget_nhd
  have hchart2' : ContMDiffAt I 𝓘(ℝ, E) 2 (chartESectionRepr (I := I) p σ)
      ((extChartAt I p).symm ((extChartAt I p) p)) := by
    simpa [extChartAt_to_inv] using hchart2
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2
      (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (extChartAt I p p) :=
    hchart2'.comp (extChartAt I p p) hsymmAt
  have hcdAt : ContDiffAt ℝ 2
      (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (extChartAt I p p) :=
    (contMDiffAt_iff_contDiffAt.mp hcomp)
  obtain ⟨U, hU, hcdOn⟩ := hcdAt.contDiffOn le_rfl (by simp)
  exact ⟨U, hU, hcdOn⟩


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [CompleteSpace E] [T2Space M] [T2Space (TangentBundle I M)] in
private lemma deriv_clm_apply_u_zero {L : ℝ → E →L[ℝ] E} {u : ℝ → E} {u' : E}
    (hL : DifferentiableAt ℝ L 0) (hu : HasDerivAt u u' 0) (hu0 : u 0 = 0) :
    deriv (fun t : ℝ => (L t) (u t)) 0 = (L 0) u' := by
  have hLF : HasFDerivAt L (fderiv ℝ L 0) 0 := hL.hasFDerivAt
  have hcompF : HasFDerivAt (fun t : ℝ => (L t) (u t))
      ((L 0).comp (ContinuousLinearMap.toSpanSingleton ℝ u') + (fderiv ℝ L 0).flip (u 0)) 0 :=
    hLF.clm_apply hu.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ => (L t) (u t))
      (((L 0).comp (ContinuousLinearMap.toSpanSingleton ℝ u') + (fderiv ℝ L 0).flip (u 0)) 1) 0 :=
    hcompF.hasDerivAt
  rw [hcomp.deriv]
  rw [hu0]
  simp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [T2Space M] in
private lemma deriv_fderiv_apply_along {f : E → E} {x : ℝ → E} {e xu : E} {x₀ : E}
    (hx₀ : x 0 = x₀) (hx : HasDerivAt x xu 0)
    (hf : DifferentiableAt ℝ (fun y : E => fderiv ℝ f y) x₀) :
    deriv (fun t : ℝ => fderiv ℝ f (x t) e) 0 =
      (fderiv ℝ (fun y : E => fderiv ℝ f y) x₀) xu e := by
  have hg : HasFDerivAt (fun y : E => fderiv ℝ f y e)
      ((fderiv ℝ (fun y : E => fderiv ℝ f y) x₀).flip e) x₀ := by
    have hc := hf.hasFDerivAt
    have hu : HasFDerivAt (fun _ : E => e) (0 : E →L[ℝ] E) x₀ :=
      hasFDerivAt_const (c := e) (x := x₀)
    simpa using hc.clm_apply hu
  have hg' : HasFDerivAt (fun y : E => fderiv ℝ f y e)
      ((fderiv ℝ (fun y : E => fderiv ℝ f y) x₀).flip e) (x 0) := by
    simpa [hx₀] using hg
  have hd := (hg'.comp 0 hx.hasFDerivAt).hasDerivAt
  have hfun : (fun t : ℝ => fderiv ℝ f (x t) e) =
      (fun y : E => fderiv ℝ f y e) ∘ x := by
    funext t
    rfl
  rw [hfun, hd.deriv]
  simp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [T2Space M] in
private lemma deriv_radial_residual_zero
    {f : E → E} {x : ℝ → E} {v : E} {C : E → E → E → E}
    (hx : HasDerivAt x v 0)
    (hx' : HasDerivAt (deriv x) (deriv (deriv x) 0) 0)
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (x 0))
    (hxd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ x t)
    (hfd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f (x t))
    (hODE : ∀ᶠ t in 𝓝 0,
      HasDerivAt (f ∘ x) (-C (deriv x t) (f (x t)) (x t)) t)
    (hadd : ∀ a b w y, C (a + b) w y = C a w y + C b w y)
    (hCv : DifferentiableAt ℝ (fun t : ℝ => C v (f (x t)) (x t)) 0)
    (hCu : DifferentiableAt ℝ
      (fun t : ℝ => C (deriv x t - v) (f (x t)) (x t)) 0)
    (hCu' : deriv (fun t : ℝ => C (deriv x t - v) (f (x t)) (x t)) 0 =
      C (deriv (deriv x) 0) (f (x 0)) (x 0))
    (hfirst : fderiv ℝ f (x 0) (deriv (deriv x) 0) +
      C (deriv (deriv x) 0) (f (x 0)) (x 0) = 0) :
    deriv (fun t : ℝ => fderiv ℝ f (x t) v + C v (f (x t)) (x t)) 0 = 0 := by
  let u : ℝ → E := fun t => deriv x t - v
  have hu0 : u 0 = 0 := by
    dsimp only [u]
    rw [hx.deriv, sub_self]
  have hu : HasDerivAt u (deriv (deriv x) 0) 0 := by
    have hsub : HasDerivAt (deriv x - fun _ : ℝ => v) (deriv (deriv x) 0) 0 := by
      simpa only [sub_zero] using hx'.sub (hasDerivAt_const (x := 0) (c := v))
    have hfun : u = (deriv x - fun _ : ℝ => v) := by
      funext t
      rfl
    rw [hfun]
    exact hsub
  have hL : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ f (x t)) 0 :=
    hf.comp 0 hx.differentiableAt
  have hAv : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ f (x t) v) 0 :=
    hL.clm_apply (differentiableAt_const (x := 0) (c := v))
  have hM : deriv (fun t : ℝ => fderiv ℝ f (x t) (u t)) 0 =
      fderiv ℝ f (x 0) (deriv (deriv x) 0) :=
    deriv_clm_apply_u_zero hL hu hu0
  have hCsplit : deriv (fun t : ℝ => C (deriv x t) (f (x t)) (x t)) 0 =
      deriv (fun t : ℝ => C v (f (x t)) (x t)) 0 +
        deriv (fun t : ℝ => C (u t) (f (x t)) (x t)) 0 := by
    have hfun : (fun t : ℝ => C (deriv x t) (f (x t)) (x t)) =
        (fun t : ℝ => C v (f (x t)) (x t)) +
          (fun t : ℝ => C (u t) (f (x t)) (x t)) := by
      funext t
      change C (deriv x t) (f (x t)) (x t) =
        C v (f (x t)) (x t) + C (deriv x t - v) (f (x t)) (x t)
      rw [← hadd]
      congr 1
      abel
    rw [hfun]
    exact deriv_add hCv hCu
  have hDsplit : deriv (fun t : ℝ => fderiv ℝ f (x t) (deriv x t)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (x t) v) 0 +
        deriv (fun t : ℝ => fderiv ℝ f (x t) (u t)) 0 := by
    have hfun : (fun t : ℝ => fderiv ℝ f (x t) (deriv x t)) =
        (fun t : ℝ => fderiv ℝ f (x t) v) +
          (fun t : ℝ => fderiv ℝ f (x t) (u t)) := by
      funext t
      change fderiv ℝ f (x t) (deriv x t) =
        fderiv ℝ f (x t) v + fderiv ℝ f (x t) (deriv x t - v)
      rw [map_sub]
      abel
    rw [hfun]
    exact deriv_add hAv (hL.clm_apply hu.differentiableAt)
  have hD : deriv (deriv (f ∘ x)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (x t) (deriv x t)) 0 := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hxd, hfd] with t hxt hft
    exact (hft.hasFDerivAt.comp_hasDerivAt t hxt.hasDerivAt).deriv
  have hDneg : deriv (deriv (f ∘ x)) 0 =
      - deriv (fun t : ℝ => C (deriv x t) (f (x t)) (x t)) 0 := by
    have heq : deriv (f ∘ x) =ᶠ[𝓝 0]
        (fun t : ℝ => - C (deriv x t) (f (x t)) (x t)) := by
      filter_upwards [hODE] with t ht
      exact ht.deriv
    rw [heq.deriv_eq]
    exact deriv.neg
  have hT : deriv (fun t : ℝ => fderiv ℝ f (x t) v + C v (f (x t)) (x t)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (x t) v) 0 +
        deriv (fun t : ℝ => C v (f (x t)) (x t)) 0 :=
    deriv_add hAv hCv
  have hML : deriv (fun t : ℝ => fderiv ℝ f (x t) (u t)) 0 +
      deriv (fun t : ℝ => C (u t) (f (x t)) (x t)) 0 = 0 := by
    rw [hM, hCu']
    exact hfirst
  have hA : deriv (fun t : ℝ => fderiv ℝ f (x t) v) 0 +
      deriv (fun t : ℝ => fderiv ℝ f (x t) (u t)) 0 =
      -(deriv (fun t : ℝ => C v (f (x t)) (x t)) 0 +
        deriv (fun t : ℝ => C (u t) (f (x t)) (x t)) 0) := by
    rw [← hDsplit, ← hD, hDneg, hCsplit]
  rw [hT]
  have hsum : (deriv (fun t : ℝ => fderiv ℝ f (x t) v) 0 +
      deriv (fun t : ℝ => C v (f (x t)) (x t)) 0) +
      (deriv (fun t : ℝ => fderiv ℝ f (x t) (u t)) 0 +
        deriv (fun t : ℝ => C (u t) (f (x t)) (x t)) 0) = 0 := by
    calc
      _ = (deriv (fun t : ℝ => fderiv ℝ f (x t) v) 0 +
          deriv (fun t : ℝ => fderiv ℝ f (x t) (u t)) 0) +
          (deriv (fun t : ℝ => C v (f (x t)) (x t)) 0 +
            deriv (fun t : ℝ => C (u t) (f (x t)) (x t)) 0) := by abel
      _ = 0 := by rw [hA, neg_add_cancel]
  simpa only [hML, add_zero] using hsum

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
private lemma chartDirSecondDerivAlongRadial_zero
    (g : SmoothRiemannianMetric I M) (p : M) (σ : Π y : M, TangentSpace I y)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (hσ : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞) (T% σ) p)
    (hODE : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
      (fun s : ℝ => chartESectionRepr (I := I) p σ (expMap (I := I) g p (s • X)))
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X))) t)
        (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t)) t)
    (hfirstAll : ∀ w : E,
      fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm)
          (extChartAt I p p) w +
        chartChristoffelContraction (I := I) g p w
          (chartESectionRepr (I := I) p σ p) (extChartAt I p p) = 0) :
    deriv (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘
          (extChartAt I p).symm) (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ
          (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t)) 0 = 0 := by
  classical
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  set f : E → E := chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm with hf
  set xcrv : ℝ → E := fun t => chartCurve (I := I) p γ t with hxcrv_def
  set sec : ℝ → E := fun t => f (xcrv t) with hsec_def
  set x₀ : E := xcrv 0 with hx₀_def
  set v : E := (X : E) with hv_def
  have hxcrv0 : xcrv 0 = x₀ := rfl
  have hγ0 : γ 0 = p := by
    rw [hγ]
    exact radialCurve_zero (I := I) g p X
  have hx₀_eq : x₀ = extChartAt I p p := by
    rw [hx₀_def, hxcrv_def]
    change chartCurve (I := I) p γ 0 = extChartAt I p p
    rw [ParallelTransport.chartCurve_def, hγ0]
  have hx₀_int : x₀ ∈ interior (extChartAt I p).target := by
    rw [hx₀_eq]
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p
      ((extChartAt I p).map_source (by rw [extChartAt_source]; exact mem_chart_source H p))
  have hxcd : ContDiffOn ℝ 2 xcrv {s : ℝ | ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} := by
    rw [hxcrv_def, hγ]
    exact radialCurve_chartCurve_contDiffOn (I := I) g p (v := X)
  have hdom_nhd : {s : ℝ | ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} ∈ 𝓝 0 := by
    have h0 : ‖(0 : ℝ) • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact GaussLemma.expMapC2Radius_pos (I := I) g p
    exact (radialCurve_domain_isOpen (I := I) g p X).mem_nhds h0
  have hxcdAt : ContDiffAt ℝ 2 xcrv 0 := hxcd.contDiffAt hdom_nhd
  have hx' : HasDerivAt xcrv v 0 := by
    have hd : deriv xcrv 0 = v := by
      rw [hxcrv_def, hγ, hv_def]
      exact radialCurve_chartCurve_deriv_zero (I := I) g p X
    have hdx : HasDerivAt xcrv (deriv xcrv 0) 0 :=
      (hxcdAt.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
    simpa [hd] using hdx
  obtain ⟨U, hU, hfcd⟩ := chartE_contDiffOn2 (I := I) p σ hσ
  obtain ⟨V, hVU, hV_open, hx₀V⟩ := _root_.mem_nhds_iff.mp hU
  have hfcdV : ContDiffOn ℝ 2 f V := hfcd.mono hVU
  have hfdV : ContDiffOn ℝ 1 (fderiv ℝ f) V :=
    ContDiffOn.fderiv_of_isOpen hfcdV hV_open (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  have hx₀V' : x₀ ∈ V := by simpa [hx₀_eq] using hx₀V
  have hfdAt : DifferentiableAt ℝ (fun y : E => fderiv ℝ f y) x₀ :=
    (hfdV.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0) x₀ hx₀V').differentiableAt
      (hV_open.mem_nhds hx₀V')
  have hx'' : HasDerivAt (deriv xcrv) (deriv (deriv xcrv) 0) 0 := by
    obtain ⟨xd, ⟨u, hu, hfd⟩, hxd_cd⟩ :=
      (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).mp hxcdAt
    have hxd_cd1 : ContDiffAt ℝ 1 (fun t : ℝ => (xd t) (1 : ℝ)) 0 :=
      hxd_cd.clm_apply (contDiffAt_const (c := (1 : ℝ)) (x := 0))
    have hderiv_eq : (deriv xcrv) =ᶠ[𝓝 0] (fun t : ℝ => (xd t) (1 : ℝ)) := by
      filter_upwards [hu] with t ht
      have hfdAt_t := hfd t ht
      have hfdr : fderiv ℝ xcrv t = xd t := hfdAt_t.fderiv
      rw [show deriv xcrv t = (fderiv ℝ xcrv t) (1 : ℝ) from rfl]
      rw [hfdr]
    have hderiv_cd : ContDiffAt ℝ 1 (deriv xcrv) 0 :=
      hxd_cd1.congr_of_eventuallyEq hderiv_eq
    exact (hderiv_cd.differentiableAt_one).hasDerivAt
  have hsrc_γ : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, γ t ∈ (extChartAt I p).source := by
    intro t ht
    rw [hγ, extChartAt_source]
    simpa using (radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hsec_eq : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)) = sec t := by
    intro t ht
    rw [hsec_def, hf]
    congr 1
    rw [hxcrv_def]
    change expMap (I := I) g p (t • X) =
      (extChartAt I p).symm (chartCurve (I := I) p γ t)
    rw [ParallelTransport.chartCurve_def, (extChartAt I p).left_inv (hsrc_γ t ht)]
  have hODE_sec : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt sec
      (- chartChristoffelContraction (I := I) g p (deriv xcrv t) (sec t) (xcrv t)) t := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [hODE, isOpen_Ioo.mem_nhds h0] with t hODE_t ht
    have hfun : (fun s : ℝ => chartESectionRepr (I := I) p σ
        (expMap (I := I) g p (s • X))) =ᶠ[𝓝 t] sec := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hsec_eq s hs
    have hval : chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)) = sec t :=
      hfun.eq_of_nhds
    have h' := hODE_t.congr_of_eventuallyEq hfun.symm
    rw [hval] at h'
    exact h'
  have hODE_at0 : HasDerivAt sec (- chartChristoffelContraction (I := I) g p v (sec 0) x₀) 0 := by
    have h' := hODE_sec.self_of_nhds
    rw [hx'.deriv, hxcrv0] at h'
    exact h'
  have hs' : deriv sec 0 = - chartChristoffelContraction (I := I) g p v (sec 0) x₀ := hODE_at0.deriv
  have hODE_at0' : HasDerivAt sec (deriv sec 0) 0 := by
    rw [hs']
    exact hODE_at0
  let u : ℝ → E := fun t => deriv xcrv t - v
  have hu0 : u 0 = 0 := by
    unfold u
    rw [hx'.deriv]
    simp
  have hu' : HasDerivAt u (deriv (deriv xcrv) 0) 0 := by
    have hsub : HasDerivAt (deriv xcrv - fun _ : ℝ => v) (deriv (deriv xcrv) 0) 0 := by
      simpa [sub_zero] using (hx''.sub (hasDerivAt_const (x := 0) (c := v)))
    exact hsub
  have hL' : deriv (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 =
      chartChristoffelContraction (I := I) g p (deriv (deriv xcrv) 0) (sec 0) x₀ := by
    have hC := deriv_chartChristoffelContraction_along (I := I) g p (x := xcrv) (u := u) (s := sec)
      (u0 := 0) (xu := v) (xuu := deriv (deriv xcrv) 0) (su := deriv sec 0)
      hx₀_int (by rfl) hu0 hx' hu' hODE_at0'
    have h1 : (fderiv ℝ (fun y : E => chartChristoffelContraction (I := I) g p 0 (sec 0) y) x₀) 0 = 0 := by
      have hfun : (fun y : E => chartChristoffelContraction (I := I) g p 0 (sec 0) y) =
          fun _ : E => (0 : E) := by
        funext y
        rw [chartChristoffelContraction_zero_left]
      rw [hfun]
      simp
    have h3 : chartChristoffelContraction (I := I) g p 0 (deriv sec 0) x₀ = 0 :=
      chartChristoffelContraction_zero_left (I := I) g p (deriv sec 0) x₀
    simpa [h1, h3] using hC
  have hBd : DifferentiableAt ℝ (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 := by
    have hcd : ContDiffOn ℝ 1 (fun z : E × E => chartChristoffelContraction (I := I) g p v z.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
      chartChristoffelContraction_constArg_contDiffOn (I := I) g p v
    have hmem : (x₀, sec 0) ∈ (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) :=
      ⟨hx₀_int, Set.mem_univ _⟩
    have hopen : IsOpen ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
      isOpen_interior.prod isOpen_univ
    have hdOn : DifferentiableOn ℝ (fun z : E × E => chartChristoffelContraction (I := I) g p v z.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) :=
      hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hHd : DifferentiableAt ℝ (fun z : E × E => chartChristoffelContraction (I := I) g p v z.2 z.1)
        (xcrv 0, sec 0) := by
      rw [hxcrv0]
      exact (hdOn (x₀, sec 0) hmem).differentiableAt (hopen.mem_nhds hmem)
    have hxy : DifferentiableAt ℝ (fun t : ℝ => (xcrv t, sec t)) 0 :=
      (hx'.differentiableAt.prodMk (hODE_at0.differentiableAt))
    have hc := hHd.comp 0 hxy
    change DifferentiableAt ℝ
      (fun t : ℝ => chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 at hc
    exact hc
  have hLd : DifferentiableAt ℝ (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 := by
    have hcd : ContDiffOn ℝ 1
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      chartChristoffelContraction_joint_contDiffOn (I := I) g p
    have hmem : (x₀, (0, sec 0)) ∈
        (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E) :=
      ⟨hx₀_int, Set.mem_univ _, Set.mem_univ _⟩
    have hopen : IsOpen
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      isOpen_interior.prod (isOpen_univ.prod isOpen_univ)
    have hdOn : DifferentiableOn ℝ
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        ((interior (extChartAt I p).target) ×ˢ (Set.univ : Set E) ×ˢ (Set.univ : Set E)) :=
      hcd.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have hHd : DifferentiableAt ℝ
        (fun z : E × E × E => chartChristoffelContraction (I := I) g p z.2.1 z.2.2 z.1)
        (xcrv 0, (u 0, sec 0)) := by
      rw [hxcrv0, hu0]
      exact (hdOn (x₀, (0, sec 0)) hmem).differentiableAt (hopen.mem_nhds hmem)
    have hxyu : DifferentiableAt ℝ (fun t : ℝ => (xcrv t, (u t, sec t))) 0 :=
      (hx'.differentiableAt.prodMk (hu'.differentiableAt.prodMk (hODE_at0.differentiableAt)))
    have hc := hHd.comp 0 hxyu
    change DifferentiableAt ℝ
      (fun t : ℝ => chartChristoffelContraction (I := I) g p (u t) (sec t) (xcrv t)) 0 at hc
    exact hc
  have hfirst : fderiv ℝ f x₀ (deriv (deriv xcrv) 0) +
      chartChristoffelContraction (I := I) g p (deriv (deriv xcrv) 0) (sec 0) x₀ = 0 := by
    have hs0_eq : sec 0 = chartESectionRepr (I := I) p σ p := by
      rw [hsec_def]
      change f (xcrv 0) = chartESectionRepr (I := I) p σ p
      rw [hf]
      rw [hxcrv0, hx₀_eq]
      change chartESectionRepr (I := I) p σ ((extChartAt I p).symm ((extChartAt I p) p)) =
        chartESectionRepr (I := I) p σ p
      rw [(extChartAt I p).left_inv (by rw [extChartAt_source]; exact mem_chart_source H p)]
    rw [hf, hx₀_eq, hs0_eq]
    exact hfirstAll (deriv (deriv xcrv) 0)
  have hxd_nhd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ xcrv t := by
    filter_upwards [hdom_nhd] with t ht
    exact (hxcd.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0) t ht).differentiableAt
      ((radialCurve_domain_isOpen (I := I) g p X).mem_nhds ht)
  have hfd_nhd : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ f (xcrv t) := by
    have hx_in_V_nhd : {t : ℝ | xcrv t ∈ V} ∈ 𝓝 0 :=
      hx'.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hx₀V')
    filter_upwards [hx_in_V_nhd] with t ht
    exact (hfcdV.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0) (xcrv t) ht).differentiableAt
      (hV_open.mem_nhds ht)
  have hfinal : deriv (fun t : ℝ =>
      fderiv ℝ f (xcrv t) v +
        chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 = 0 :=
    deriv_radial_residual_zero (f := f) (x := xcrv) (v := v)
      (C := chartChristoffelContraction (I := I) g p) hx' hx'' hfdAt hxd_nhd hfd_nhd hODE_sec
      (by
        intro a b w y
        rw [ParallelTransport.contraction_add_left (I := I) (v₁ := a) (v₂ := b) (w := w)])
      hBd hLd hL' hfirst
  have hfun_eq : (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (chartCurve (I := I) p γ t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p γ t)) =ᶠ[𝓝 0]
      (fun t : ℝ => fderiv ℝ f (xcrv t) v + chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    rw [← hf, ← hv_def, hsec_eq t ht]
  have hderiv_eq : deriv (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm) (chartCurve (I := I) p γ t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p γ t)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (xcrv t) v + chartChristoffelContraction (I := I) g p v (sec t) (xcrv t)) 0 :=
    hfun_eq.deriv_eq
  rwa [hderiv_eq]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E]
  [T2Space (TangentBundle I M)] in
private lemma chartE_covDerivAt (g : SmoothRiemannianMetric I M) (p : M)
    {σ : Π x : M, TangentSpace I x} {y : M}
    (hy : y ∈ chartLeviCivitaGoodSet (I := I) p)
    (hσ : MDiffAt (T% σ) y) (v : TangentSpace I y) :
    trivToE (I := I) p y ((leviCivitaConnection (I := I) g).toFun σ y v) =
      fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm)
          (extChartAt I p y) (trivToE (I := I) p y v) +
        chartChristoffelContraction (I := I) g p (trivToE (I := I) p y v)
          (chartESectionRepr (I := I) p σ y) (extChartAt I p y) := by
  classical
  have h1 := (leviCivitaConnection_chart_apply (I := I) g p hy hσ v)
  have h2 := chartLeviCivita_apply (I := I) g p σ hy v
  have hc := correction_eq_contr (I := I) g p y (chartESectionRepr (I := I) p σ y) v
  rw [h1, h2]
  rw [hc]
  rw [(trivializationAt E (TangentSpace (I)) (p)).continuousLinearMapAt_symmL (R := ℝ) (chartLeviCivitaGoodSet_mem_baseSet (I := I) hy)]

omit [NeZero (Module.finrank ℝ E)] in
theorem covDeriv_center_eq_zero_of_chartODE
    (g : SmoothRiemannianMetric I M) (p : M) (σ : Π y : M, TangentSpace I y)
    {X : TangentSpace I p} (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (hσ : MDiffAt (T% σ) p)
    (hODE : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
      (fun s : ℝ => chartESectionRepr (I := I) p σ (expMap (I := I) g p (s • X)))
      (- chartChristoffelContraction (I := I) g p
        (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X))) t)
        (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t)) t) :
    (leviCivitaConnection (I := I) g).toFun σ p X = 0 := by
  classical
  set x : ℝ → E := fun t => chartCurve (I := I) p
    (fun s : ℝ => expMap (I := I) g p (s • X)) t with hx
  set f : E → E := chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm with hf
  have hx0 : x 0 = extChartAt I p p := by
    rw [hx]
    change chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) 0 =
      extChartAt I p p
    rw [ParallelTransport.chartCurve_def, radialCurve_zero]
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  have hx0_int : extChartAt I p p ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p
      ((extChartAt I p).map_source (by rw [extChartAt_source]; exact mem_chart_source H p))
  have hf_diff : DifferentiableAt ℝ f (x 0) := by
    have h := (mdifferentiableAt_section_iff_chartE_fderiv (I := I) p σ
      (mem_chart_source H p) hbase hx0_int).mp hσ
    simpa [f, hx0] using h
  have hx_cd : ContDiffOn ℝ 2 x
      {s : ℝ | ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} := by
    rw [hx]
    exact radialCurve_chartCurve_contDiffOn (I := I) g p (v := X)
  have hdom_nhd : {s : ℝ | ‖s • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p} ∈ 𝓝 (0 : ℝ) := by
    have h0 : ‖(0 : ℝ) • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact GaussLemma.expMapC2Radius_pos (I := I) g p
    exact (radialCurve_domain_isOpen (I := I) g p X).mem_nhds h0
  have hx_at : ContDiffAt ℝ 2 x 0 := hx_cd.contDiffAt hdom_nhd
  have hx_deriv_x : HasDerivAt x (X : E) 0 := by
    have hd : deriv x 0 = (X : E) := by
      rw [hx]
      exact radialCurve_chartCurve_deriv_zero (I := I) g p X
    have h := (hx_at.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasDerivAt
    simpa [hd] using h
  have hx_deriv : HasDerivAt (chartCurve (I := I) p
      (fun s : ℝ => expMap (I := I) g p (s • X))) (X : E) 0 := by
    simpa only [hx] using hx_deriv_x
  have hsrc_nhd : ∀ᶠ t in 𝓝 (0 : ℝ),
      expMap (I := I) g p (t • X) ∈ (extChartAt I p).source := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    rw [extChartAt_source]
    exact radialCurve_mem_chartAt_source_of_lt_radialRadius (I := I) g p hX
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfun : (fun t : ℝ => chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • X))) =ᶠ[𝓝 (0 : ℝ)]
      (f ∘ x) := by
    filter_upwards [hsrc_nhd] with t ht
    rw [hf, Function.comp_apply]
    congr 1
    rw [hx]
    change expMap (I := I) g p (t • X) =
      (extChartAt I p).symm (chartCurve (I := I) p
        (fun s : ℝ => expMap (I := I) g p (s • X)) t)
    rw [ParallelTransport.chartCurve_def, (extChartAt I p).left_inv ht]
  have hODE0 : HasDerivAt (fun t : ℝ => chartESectionRepr (I := I) p σ
      (expMap (I := I) g p (t • X)))
      (- chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ p) (extChartAt I p p)) 0 := by
    have h := hODE.self_of_nhds
    have h0X : expMap (I := I) g p ((0 : ℝ) • X) = p :=
      radialCurve_zero (I := I) g p X
    have hcurve0 : chartCurve (I := I) p
        (fun s : ℝ => expMap (I := I) g p (s • X)) 0 = extChartAt I p p := by
      rw [ParallelTransport.chartCurve_def, h0X]
    rw [hx_deriv.deriv, h0X, hcurve0] at h
    exact h
  have hchain : HasDerivAt (fun t : ℝ => chartESectionRepr (I := I) p σ
      (expMap (I := I) g p (t • X)))
      (fderiv ℝ f (extChartAt I p p) (X : E)) 0 := by
    have hcomp : HasDerivAt (f ∘ x) (fderiv ℝ f (x 0) (X : E)) 0 :=
      hf_diff.hasFDerivAt.comp_hasDerivAt 0 hx_deriv_x
    have hcomp' : HasDerivAt (f ∘ x) (fderiv ℝ f (extChartAt I p p) (X : E)) 0 := by
      simpa [hx0] using hcomp
    exact hcomp'.congr_of_eventuallyEq hfun
  have heq : fderiv ℝ f (extChartAt I p p) (X : E) =
      - chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p σ p) (extChartAt I p p) :=
    hchain.unique hODE0
  have hchart := chartE_covDerivAt (I := I) g p (σ := σ)
    (self_mem_chartLeviCivitaGoodSet (I := I) p) hσ X
  have hzero : trivToE (I := I) p p ((leviCivitaConnection (I := I) g).toFun σ p X) = 0 := by
    rw [hchart, trivToE_self_eq, heq]
    abel
  rw [← (trivializationAt E (TangentSpace (I)) (p)).symmL_continuousLinearMapAt (R := ℝ) hbase ((leviCivitaConnection (I := I) g).toFun σ p X),
    hzero, map_zero]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
lemma exists_pos_smul_norm_lt_radialRadius
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    ∃ d : ℝ, 0 < d ∧ ‖((d • v : TangentSpace I p) : E)‖ < radialRadius (I := I) g p := by
  let d : ℝ := radialRadius (I := I) g p / (2 * (‖(v : E)‖ + 1))
  have hd_pos : 0 < d := by
    unfold d
    exact div_pos (radialRadius_pos (I := I) g p) (by positivity)
  have hd_norm : ‖((d • v : TangentSpace I p) : E)‖ < radialRadius (I := I) g p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
    have hden : (‖(v : E)‖ + 1 : ℝ) ≠ 0 := by positivity
    have hd1 : d * (‖(v : E)‖ + 1) = radialRadius (I := I) g p / 2 := by
      unfold d
      field_simp [hden]
    have hlt : d * ‖(v : E)‖ < radialRadius (I := I) g p / 2 := by
      rw [← hd1]
      exact mul_lt_mul_of_pos_left (by linarith) hd_pos
    linarith [radialRadius_pos (I := I) g p]
  exact ⟨d, hd_pos, hd_norm⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem secondCovDeriv_center_eq_zero_of_chartODE
    (g : SmoothRiemannianMetric I M) (p : M) (σ : Π y : M, TangentSpace I y)
    {X w : TangentSpace I p} {c : ℝ} (hc : 0 < c) (hXw : X = c • w)
    (hX : ‖(X : E)‖ < radialRadius (I := I) g p)
    (hσ : ContMDiffAt I I.tangent (∞ : WithTop ℕ∞) (T% σ) p)
    (hODE : ∀ Y : TangentSpace I p, ‖(Y : E)‖ < radialRadius (I := I) g p →
      ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
        (fun s : ℝ => chartESectionRepr (I := I) p σ (expMap (I := I) g p (s • Y)))
        (- chartChristoffelContraction (I := I) g p
          (deriv (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • Y))) t)
          (chartESectionRepr (I := I) p σ (expMap (I := I) g p (t • Y)))
          (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • Y)) t)) t) :
    (leviCivitaConnection (I := I) g).toFun
      (fun y : M => (leviCivitaConnection (I := I) g).toFun σ y
        (coordExtensionTangent (I := I) p w y)) p X = 0 := by
  classical
  have hfirstAll : ∀ v : E,
      fderiv ℝ (chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm)
          (extChartAt I p p) v +
        chartChristoffelContraction (I := I) g p v
          (chartESectionRepr (I := I) p σ p) (extChartAt I p p) = 0 := by
    intro v
    have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H p
    have hσmd : MDiffAt (T% σ) p := hσ.mdifferentiableAt (by decide)
    obtain ⟨d, hd_pos, hd_norm⟩ :=
      exists_pos_smul_norm_lt_radialRadius (I := I) g p
        (trivFromE (I := I) p p v)
    have hzero := covDeriv_center_eq_zero_of_chartODE (I := I) g p σ hd_norm hσmd
      (hODE (d • trivFromE (I := I) p p v) hd_norm)
    have hlin : (leviCivitaConnection (I := I) g).toFun σ p (d • trivFromE (I := I) p p v) =
        d • (leviCivitaConnection (I := I) g).toFun σ p (trivFromE (I := I) p p v) :=
      map_smul _ d _
    rw [hlin] at hzero
    have hzero' : (leviCivitaConnection (I := I) g).toFun σ p (trivFromE (I := I) p p v) = 0 :=
      (smul_eq_zero.mp hzero).resolve_left (ne_of_gt hd_pos)
    have hchart := chartE_covDerivAt (I := I) g p (σ := σ)
      (self_mem_chartLeviCivitaGoodSet (I := I) p) hσmd (trivFromE (I := I) p p v)
    rw [hzero', map_zero, (trivializationAt E (TangentSpace (I)) (p)).continuousLinearMapAt_symmL (R := ℝ) hbase v] at hchart
    exact hchart.symm
  set W' : Π y : M, TangentSpace I y := fun y =>
    (leviCivitaConnection (I := I) g).toFun σ y (coordExtensionTangent (I := I) p w y) with hW'
  set v₀ : E := tangentCoord (I := I) p w with hv₀
  set γ : ℝ → M := fun s => expMap (I := I) g p (s • X) with hγ
  set f : E → E := chartESectionRepr (I := I) p σ ∘ (extChartAt I p).symm with hf
  set N : ℝ → E := fun t =>
    (fderiv ℝ f (chartCurve (I := I) p γ t)) v₀ +
      chartChristoffelContraction (I := I) g p v₀ (f (chartCurve (I := I) p γ t))
        (chartCurve (I := I) p γ t) with hN_def
  have hwE : (w : E) = v₀ := by
    rw [hv₀, tangentCoord]
    exact (trivToE_self_eq (I := I) p w).symm
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hXE : (X : E) = c • v₀ := by
    rw [← trivToE_self_eq (I := I) p X]
    rw [hXw]
    rw [map_smul]
    rw [trivToE_self_eq (I := I) p w]
    rw [hwE]
  have hγ0 : γ 0 = p := by simpa [hγ] using (radialCurve_zero (I := I) g p X)
  have hγvelocity : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    rw [hγ]
    exact radialCurve_velocity (I := I) g p X
  have hγ2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ 0 := by
    rw [hγ]
    have h0 : ‖(0 : ℝ) • (X : E)‖ < GaussLemma.expMapC2Radius (I := I) g p := by
      rw [zero_smul, norm_zero]
      exact GaussLemma.expMapC2Radius_pos (I := I) g p
    exact GaussLemma.radialCurve_contMDiffAt2 (I := I) g p (X : E) 0 h0
  have hvelE : deriv (chartCurve (I := I) p γ) 0 = (X : E) :=
    radialCurve_chartCurve_deriv_zero (I := I) g p X
  have hvelE' : deriv (chartCurve (I := I) p γ) 0 = c • v₀ := by
    rw [hvelE, hXE]
  have hx₀ : chartCurve (I := I) p γ 0 = extChartAt I p p := by
    rw [ParallelTransport.chartCurve_def, hγ0]
  have hσmd : MDiffAt (T% σ) p := hσ.mdifferentiableAt (by decide)
  have hσ_at2 : ContMDiffAt I I.tangent (2 : WithTop ℕ∞) (T% σ) p :=
    hσ.of_le (by exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  obtain ⟨u, hu, hσu2⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)).mp hσ_at2
  obtain ⟨u₀, hu₀u, hu₀_open, hp₀⟩ := _root_.mem_nhds_iff.mp hu
  let e := trivializationAt E (TangentSpace I) p
  have hpe : p ∈ e.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H p
  let V : Set M := u₀ ∩ e.baseSet
  have hV_open : IsOpen V := hu₀_open.inter e.open_baseSet
  have hpV : p ∈ V := ⟨hp₀, hpe⟩
  have hσV : ContMDiffOn I I.tangent (2 : WithTop ℕ∞) (T% σ) V :=
    hσu2.mono (fun y hy => hu₀u hy.1)
  have hmdW' : MDiffAt (T% W') p := by
    have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
        (leviCivitaConnection (I := I) g) (1 : WithTop ℕ∞) :=
      leviCivitaConnection_contMDiffCovariantDerivativeLocally_one (I := I) (M := M) g
    have hcovσ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, (leviCivitaConnection (I := I) g).toFun σ y⟩ :
          TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))) V := by
      exact (hcov hV_open).contMDiff hσV
    have hDaV : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (T% (coordExtensionTangent (I := I) p w)) V := by
      have hbase : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
          (T% (coordExtensionTangent (I := I) p w)) e.baseSet :=
        (coordExtensionTangent_contMDiffOn (I := I) p w).of_le
          (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ (⊤ : ℕ∞)))
      exact hbase.mono (fun y hy => hy.2)
    have hW'V : ContMDiffOn I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞) (T% W') V := by
      simpa [W', hW', leviCivitaConnection] using (hcovσ.clm_bundle_apply hDaV)
    have hW'at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞) (T% W') p := by
      exact (hW'V p hpV).contMDiffAt (hV_open.mem_nhds hpV)
    exact hW'at.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hsrcγ_nhd : γ ⁻¹' (extChartAt I p).source ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt γ 0 := hγ2.continuousAt
    have hmem : p ∈ (extChartAt I p).source := by
      rw [extChartAt_source]
      exact mem_chart_source H p
    have hsrc_open : IsOpen (extChartAt I p).source := by
      rw [extChartAt_source]
      exact (chartAt H p).open_source
    exact hcont.preimage_mem_nhds (by simpa [hγ0] using (hsrc_open.mem_nhds hmem))
  have hγu₀_nhd : γ ⁻¹' u₀ ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt γ 0 := hγ2.continuousAt
    exact hcont.preimage_mem_nhds (by simpa [hγ0] using (hu₀_open.mem_nhds hp₀))
  have hgood_nhd : γ ⁻¹' (chartLeviCivitaGoodSet (I := I) p) ∈ 𝓝 (0 : ℝ) := by
    have hcont : ContinuousAt γ 0 := hγ2.continuousAt
    exact hcont.preimage_mem_nhds
      (by simpa [hγ0] using
        ((chartLeviCivitaGoodSet_isOpen (I := I) p).mem_nhds (self_mem_chartLeviCivitaGoodSet (I := I) p)))
  have hsec_id : ∀ t : ℝ, t ∈ γ ⁻¹' (extChartAt I p).source →
      chartESectionRepr (I := I) p σ (γ t) = f (chartCurve (I := I) p γ t) := by
    intro t ht
    rw [hf]
    congr 1
    rw [ParallelTransport.chartCurve_def]
    exact ((extChartAt I p).left_inv ht).symm
  have hcore := chartDirSecondDerivAlongRadial_zero (I := I) g p σ hX hσ (hODE X hX) hfirstAll
  have hlinN : (fun t : ℝ =>
      (fderiv ℝ (chartESectionRepr (I := I) p (σ) ∘
          (extChartAt I p).symm) (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t))
        (X : E) +
      chartChristoffelContraction (I := I) g p (X : E)
        (chartESectionRepr (I := I) p (σ)
          (expMap (I := I) g p (t • X)))
        (chartCurve (I := I) p (fun s : ℝ => expMap (I := I) g p (s • X)) t)) =ᶠ[𝓝 (0 : ℝ)]
    (fun t : ℝ => c • N t) := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0, hsrcγ_nhd] with t ht ht_source
    rw [← hγ, ← hf]
    change (fderiv ℝ f (chartCurve (I := I) p γ t)) (X : E) +
        chartChristoffelContraction (I := I) g p (X : E)
          (chartESectionRepr (I := I) p σ (γ t)) (chartCurve (I := I) p γ t) =
      c • N t
    rw [hsec_id t ht_source]
    rw [hXE]
    rw [map_smul]
    rw [ParallelTransport.contraction_smul_left c v₀ (f (chartCurve (I := I) p γ t))]
    rw [smul_add]
  have hNderiv0 : deriv N 0 = 0 := by
    have hcs : deriv (fun t : ℝ => c • N t) 0 = c • deriv N 0 := by
      change (fderiv ℝ (c • N) 0) (1 : ℝ) = c • (fderiv ℝ N 0) (1 : ℝ)
      rw [fderiv_const_smul_field (𝕜 := ℝ) (c := c) (f := N)]
      rfl
    have hc0 : c • deriv N 0 = 0 := by
      rw [← hcs]
      rw [hlinN.symm.deriv_eq]
      exact hcore
    exact (smul_eq_zero.mp hc0).resolve_left hc_ne
  have hrep_eq : chartRepAt (I := I) γ (fun s => W' (γ s)) 0 =ᶠ[𝓝 (0 : ℝ)] N := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    filter_upwards [isOpen_Ioo.mem_nhds h0, hsrcγ_nhd, hγu₀_nhd, hgood_nhd] with s hs hs_source hs_u₀ hs_good
    rw [chartRepAt_apply]
    rw [hγ0]
    rw [hW']
    have hσy : MDiffAt (T% σ) (γ s) := by
      have hγsV : γ s ∈ V := ⟨hs_u₀,
        chartLeviCivitaGoodSet_mem_baseSet (I := I) hs_good⟩
      exact (hσV.contMDiffAt (hV_open.mem_nhds hγsV)).mdifferentiableAt (by norm_num)
    have hchart := chartE_covDerivAt (I := I) g p hs_good hσy
      (coordExtensionTangent (I := I) p w (γ s))
    rw [hchart]
    have hdir : trivToE (I := I) p (γ s)
        (coordExtensionTangent (I := I) p w (γ s)) = v₀ := by
      simpa [hv₀] using chartE_section_repr_coordExtensionTangent_eq
        (I := I) p w (chartLeviCivitaGoodSet_mem_baseSet (I := I) hs_good)
    rw [hdir]
    rw [hsec_id s hs_source]
    rfl
  have hrep_deriv0 : deriv (chartRepAt (I := I) γ (fun s => W' (γ s)) 0) 0 = 0 := by
    rw [hrep_eq.deriv_eq]
    exact hNderiv0
  have hWp : trivToE (I := I) p p (W' p) = 0 := by
    rw [hW']
    have hchartp := chartE_covDerivAt (I := I) g p (self_mem_chartLeviCivitaGoodSet (I := I) p) hσmd
      (coordExtensionTangent (I := I) p w p)
    rw [hchartp]
    have hdir : trivToE (I := I) p p (coordExtensionTangent (I := I) p w p) = v₀ := by
      simpa [hv₀] using chartE_section_repr_coordExtensionTangent_eq
        (I := I) p w (chartLeviCivitaGoodSet_mem_baseSet (I := I)
          (self_mem_chartLeviCivitaGoodSet (I := I) p))
    rw [hdir]
    exact hfirstAll v₀
  have hrep0 : chartRepAt (I := I) γ (fun s => W' (γ s)) 0 0 = 0 := by
    rw [chartRepAt_apply]
    rw [hγ0]
    exact hWp
  have hpar : covDerivAlong (I := I) g γ (fun s => W' (γ s)) 0 = 0 := by
    rw [covDerivAlong_def]
    rw [hγ0]
    have hz : chartCovDerivAlong (I := I) g p γ (chartRepAt (I := I) γ (fun s => W' (γ s)) 0) 0 = 0 := by
      rw [ParallelTransport.chartCovDerivAlong_def]
      rw [hrep_deriv0]
      rw [hrep0]
      rw [hvelE']
      rw [hx₀]
      simp
    change trivFromE (I := I) p p
      (chartCovDerivAlong (I := I) g p γ (chartRepAt (I := I) γ (fun s => W' (γ s)) 0) 0) = 0
    rw [hz]
    exact map_zero (trivFromE (I := I) p p)
  have hbridge := Comparison.Variation.Covariant.covDerivAlong_eq_leviCivita_of_eventuallyEq (I := I) g γ 0
    (hγ2.of_le (by norm_num)) (by simpa [hγ0] using hmdW') (hV := by rfl)
  have hb : covDerivAlong (I := I) g γ (fun s => W' (γ s)) 0 =
      (leviCivitaConnection (I := I) g).toFun W' p (c • w) := by
    rw [hbridge]
    rw [hγ0]
    have hvel : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = c • w := by
      rw [hγvelocity, hXw]
    change (leviCivitaConnection (I := I) g).toFun W' p (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
      (leviCivitaConnection (I := I) g).toFun W' p (c • w)
    rw [hvel]
  have hmain : (leviCivitaConnection (I := I) g).toFun W' p (c • w) = 0 := by
    rw [← hb]
    exact hpar
  simpa [hW', hXw, coordExtensionTangent_self] using hmain




end DifferentialGeometry.Geometry.Geodesic
