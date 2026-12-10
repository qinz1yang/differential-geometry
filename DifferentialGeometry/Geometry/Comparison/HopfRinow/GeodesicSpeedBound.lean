module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
public import DifferentialGeometry.Geometry.Geodesic.Maximal.Interval
public import DifferentialGeometry.Geometry.Metric.Path.Speed
public import DifferentialGeometry.Topology.EMetricSpace.Cauchy
public import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Basic
public import DifferentialGeometry.Topology.MetricSpace.CompactMinimizingCurve
public import DifferentialGeometry.Topology.MetricSpace.PathVariation
public import DifferentialGeometry.Analysis.Calculus.Variation.Comparison

public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Comparison.HopfRinow




open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
theorem chartCoord_mfderiv_eq_fderiv_at
    {γ : ℝ → M} {α : M} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s)
    (hs : γ s ∈ (chartAt H α).source) :
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s))
        ((mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) =
      (fderiv ℝ ((extChartAt I α) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I)
        (x₀ := α) (x := γ s) hs]
  have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) (γ s) :=
    mdifferentiableAt_extChartAt (I := I) (x := α) hs
  have hchain :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I α) ∘ γ) s =
        (mfderiv I 𝓘(ℝ, E) (extChartAt I α) (γ s)).comp
          (mfderiv 𝓘(ℝ, ℝ) I γ s) :=
    mfderiv_comp s hφ_mdiff hγ
  have hmf_eq_f :
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I α) ∘ γ) s =
        fderiv ℝ ((extChartAt I α) ∘ γ) s :=
    mfderiv_eq_fderiv (𝕜 := ℝ) (f := (extChartAt I α) ∘ γ) (x := s)
  have hRHS :
      (fderiv ℝ ((extChartAt I α) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ) =
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I α) (γ s)).comp
            (mfderiv 𝓘(ℝ, ℝ) I γ s)) (1 : ℝ) := by
    rw [← hmf_eq_f, hchain]; rfl
  rw [hRHS]; rfl

omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
theorem raw_mfderiv_eq_symmL_fderiv_at
    {γ : ℝ → M} {α : M} {s : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s)
    (hs : γ s ∈ (chartAt H α).source) :
    ((mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ) : E) =
      ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s))
        ((fderiv ℝ ((extChartAt I α) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ)) := by
  have hCC := chartCoord_mfderiv_eq_fderiv_at (I := I) (γ := γ) (α := α)
    (s := s) hγ hs
  have hbaseSet : γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hs
  have hround :
      ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s))
          (((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s))
            ((mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ))) =
        ((mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ)) :=
    (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt
      (R := ℝ) hbaseSet _
  calc ((mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ) : E)
      = ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s))
          (((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ (γ s))
            ((mfderiv 𝓘(ℝ, ℝ) I γ s : ℝ →L[ℝ] _) (1 : ℝ))) := hround.symm
    _ = ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s))
          ((fderiv ℝ ((extChartAt I α) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ)) := by rw [hCC]

omit [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem geodesic_speed_constant
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M}
    (hγ : IsGeodesic (I := I) g γ) (hγ_C1 : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    ∀ s t : ℝ,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ s 1) =
        (g.inner (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hγ_mdiff : MDifferentiable 𝓘(ℝ, ℝ) I γ := hγ_C1.mdifferentiable (by norm_num)
  set F : ℝ → ℝ := fun t =>
      (g.inner (γ t)) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t 1) with hF_def
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have hγ_eq : HasGeodesicEquationAt (I := I) g γ t := hγ t
    set α : M := γ t with hα_def
    obtain ⟨-, v, a, hv, hev, ha, hgeo⟩ := hγ_eq
    set u : ℝ → E := AlongCurve.chartCurve (I := I) α γ with hu_def
    set V : ℝ → E := fun s => deriv u s with hV_def
    have hv' : HasDerivAt u v t := hv
    have hev' : ∀ᶠ s in nhds t, HasDerivAt u (deriv u s) s := hev
    have ha' : HasDerivAt V a t := ha
    have hVt : V t = v := by rw [hV_def]; exact hv'.deriv
    have hut_source : γ t ∈ (chartAt H α).source := by
      rw [hα_def]; exact mem_chart_source H (γ t)
    have hut_ext_source : γ t ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hut_source
    have hut_target : extChartAt I α (γ t) ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hut_ext_source
    have hmem : u t ∈ interior (extChartAt I α).target := by
      rw [hu_def, chartCurve_def]
      exact extChartAt_target_subset_interior_of_boundaryless (I := I) α hut_target
    have hDV0 :
        a + chartChristoffelContraction (I := I) g α v v (u t) = 0 := by
      rw [hu_def, chartCurve_def]; exact hgeo
    have hcov := chartGramAlongCurve_hasDerivAt_covariant (I := I) g α γ V V
      (uPrime := fun _ => v) (Vprime := fun _ => a) (Wprime := fun _ => a)
      (t := t) hv' hmem ha' ha'
    have hval0 :
        (∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j (u t) *
              chartCoord (E := E) l
                (a + chartChristoffelContraction (I := I) g α v (V t) (u t)) *
              chartCoord (E := E) j (V t))
          + (∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i l (u t) *
              chartCoord (E := E) i (V t) *
              chartCoord (E := E) l
                (a + chartChristoffelContraction (I := I) g α v (V t) (u t)))
        = 0 := by
      have hcorr0 :
          a + chartChristoffelContraction (I := I) g α v (V t) (u t) = 0 := by
        rw [hVt]; exact hDV0
      simp only [hcorr0, chartCoord_zero, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
    have hcov0 : HasDerivAt (fun s => AlongCurve.chartGramAlongCurve (I := I) g α γ V V s)
        0 t := by
      have := hcov
      rw [hval0] at this
      exact this
    have hF_eq : F =ᶠ[nhds t] (fun s => AlongCurve.chartGramAlongCurve (I := I) g α γ V V s) := by
      have hsrc_nhds : {s : ℝ | γ s ∈ (chartAt H α).source} ∈ nhds t := by
        have hcont : Continuous γ := hγ_C1.continuous
        exact hcont.continuousAt.preimage_mem_nhds
          ((chartAt H α).open_source.mem_nhds hut_source)
      filter_upwards [hev', hsrc_nhds] with s hus hsrc
      have hγ_s : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := hγ_mdiff s
      have hraw := raw_mfderiv_eq_symmL_fderiv_at (I := I) (γ := γ)
        (α := α) (s := s) hγ_s hsrc
      have hfderiv_eq :
          (fderiv ℝ ((extChartAt I α) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ) = V s := rfl
      have hmf : (mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ) =
          ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s)) (V s) := by
        rw [hraw, hfderiv_eq]
      change F s = AlongCurve.chartGramAlongCurve (I := I) g α γ V V s
      have hFs : F s =
          (g.inner (γ s))
            (((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s)) (V s))
            (((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s)) (V s)) := by
        rw [hF_def]
        change (g.inner (γ s)) ((mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ))
            ((mfderiv 𝓘(ℝ, ℝ) I γ s) (1 : ℝ)) = _
        rw [hmf]
      rw [hFs, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α (x := γ s)
        (V s) (V s)]
      rw [chartGramAlongCurve_def]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hinv : (extChartAt I α).symm (u s) = γ s := by
        rw [hu_def, chartCurve_def]
        exact (extChartAt I α).left_inv (by
          rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrc)
      rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, hinv]
    exact hcov0.congr_of_eventuallyEq hF_eq
  have hF_diff : Differentiable ℝ F :=
    fun t => (hF_deriv t).differentiableAt
  have hF_deriv_eq : ∀ t : ℝ, deriv F t = 0 :=
    fun t => (hF_deriv t).deriv
  have hF_const : ∀ s t : ℝ, F s = F t :=
    fun s t => is_const_of_deriv_eq_zero hF_diff hF_deriv_eq s t
  exact hF_const

omit [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_speedSq_hasDerivAt_zero
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : IsGeodesicOn (I := I) g γ s)
    (hγ_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s) :
    HasDerivAt (fun r =>
      (g.inner (γ r)) (mfderiv 𝓘(ℝ, ℝ) I γ r 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ r 1)) 0 t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hγ_mdiff_on : MDifferentiableOn 𝓘(ℝ, ℝ) I γ s :=
    hγ_C1.mdifferentiableOn (by norm_num)
  have hγ_mdiffAt : ∀ r ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ) I γ r :=
    fun r hr => (hγ_mdiff_on r hr).mdifferentiableAt (hs.mem_nhds hr)
  set F : ℝ → ℝ := fun r =>
      (g.inner (γ r)) (mfderiv 𝓘(ℝ, ℝ) I γ r 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ r 1) with hF_def
  have hγ_eq : HasGeodesicEquationAt (I := I) g γ t := hγ t ht
  set α : M := γ t with hα_def
  obtain ⟨-, v, a, hv, hev, ha, hgeo⟩ := hγ_eq
  set u : ℝ → E := AlongCurve.chartCurve (I := I) α γ with hu_def
  set V : ℝ → E := fun r => deriv u r with hV_def
  have hv' : HasDerivAt u v t := hv
  have ha' : HasDerivAt V a t := ha
  have hVt : V t = v := by rw [hV_def]; exact hv'.deriv
  have hut_source : γ t ∈ (chartAt H α).source := by
    rw [hα_def]; exact mem_chart_source H (γ t)
  have hut_ext_source : γ t ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hut_source
  have hut_target : extChartAt I α (γ t) ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hut_ext_source
  have hmem : u t ∈ interior (extChartAt I α).target := by
    rw [hu_def, chartCurve_def]
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) α hut_target
  have hDV0 : a + chartChristoffelContraction (I := I) g α v v (u t) = 0 := by
    rw [hu_def, chartCurve_def]; exact hgeo
  have hcov := chartGramAlongCurve_hasDerivAt_covariant (I := I) g α γ V V
    (uPrime := fun _ => v) (Vprime := fun _ => a) (Wprime := fun _ => a)
    (t := t) hv' hmem ha' ha'
  have hval0 :
      (∑ l : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l j (u t) *
            chartCoord (E := E) l
              (a + chartChristoffelContraction (I := I) g α v (V t) (u t)) *
            chartCoord (E := E) j (V t))
        + (∑ i : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α i l (u t) *
            chartCoord (E := E) i (V t) *
            chartCoord (E := E) l
              (a + chartChristoffelContraction (I := I) g α v (V t) (u t)))
      = 0 := by
    have hcorr0 :
        a + chartChristoffelContraction (I := I) g α v (V t) (u t) = 0 := by
      rw [hVt]; exact hDV0
    simp only [hcorr0, chartCoord_zero, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hcov0 : HasDerivAt (fun r => AlongCurve.chartGramAlongCurve (I := I) g α γ V V r)
      0 t := by
    have := hcov
    rw [hval0] at this
    exact this
  have hF_eq : F =ᶠ[nhds t] (fun r => AlongCurve.chartGramAlongCurve (I := I) g α γ V V r) := by
    have hsrc_nhds : {r : ℝ | γ r ∈ (chartAt H α).source} ∈ nhds t := by
      have hcont : ContinuousAt γ t :=
        (hγ_C1.continuousOn.continuousAt (hs.mem_nhds ht))
      exact hcont.preimage_mem_nhds
        ((chartAt H α).open_source.mem_nhds hut_source)
    have hs_nhds : s ∈ nhds t := hs.mem_nhds ht
    filter_upwards [hev, hsrc_nhds, hs_nhds] with r hur hsrc hrs
    have hγ_r : MDifferentiableAt 𝓘(ℝ, ℝ) I γ r := hγ_mdiffAt r hrs
    have hraw := raw_mfderiv_eq_symmL_fderiv_at (I := I) (γ := γ)
      (α := α) (s := r) hγ_r hsrc
    have hfderiv_eq :
        (fderiv ℝ ((extChartAt I α) ∘ γ) r : ℝ →L[ℝ] E) (1 : ℝ) = V r := rfl
    have hmf : (mfderiv 𝓘(ℝ, ℝ) I γ r) (1 : ℝ) =
        ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ r)) (V r) := by
      rw [hraw, hfderiv_eq]
    change F r = AlongCurve.chartGramAlongCurve (I := I) g α γ V V r
    have hFr : F r =
        (g.inner (γ r))
          (((trivializationAt E (TangentSpace I) α).symmL ℝ (γ r)) (V r))
          (((trivializationAt E (TangentSpace I) α).symmL ℝ (γ r)) (V r)) := by
      rw [hF_def]
      change (g.inner (γ r)) ((mfderiv 𝓘(ℝ, ℝ) I γ r) (1 : ℝ))
          ((mfderiv 𝓘(ℝ, ℝ) I γ r) (1 : ℝ)) = _
      rw [hmf]
    rw [hFr, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α (x := γ r)
      (V r) (V r)]
    rw [chartGramAlongCurve_def]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hinv : (extChartAt I α).symm (u r) = γ r := by
      rw [hu_def, chartCurve_def]
      exact (extChartAt I α).left_inv (by
        rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrc)
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, hinv]
  exact hcov0.congr_of_eventuallyEq hF_eq

omit [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_speedSq_const
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t₀ t₁ : ℝ}
    (hs : IsOpen s)
    (hγ : IsGeodesicOn (I := I) g γ s)
    (hγ_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s)
    (hIcc : Set.Icc (min t₀ t₁) (max t₀ t₁) ⊆ s) :
    (g.inner (γ t₀)) (mfderiv 𝓘(ℝ, ℝ) I γ t₀ 1) (mfderiv 𝓘(ℝ, ℝ) I γ t₀ 1) =
      (g.inner (γ t₁)) (mfderiv 𝓘(ℝ, ℝ) I γ t₁ 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ t₁ 1) := by
  set F : ℝ → ℝ := fun r =>
      (g.inner (γ r)) (mfderiv 𝓘(ℝ, ℝ) I γ r 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ r 1) with hF_def
  rcases eq_or_ne t₀ t₁ with rfl | hne
  · rfl
  set K : Set ℝ := Set.Icc (min t₀ t₁) (max t₀ t₁) with hK_def
  have hmin_lt_max : min t₀ t₁ < max t₀ t₁ := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  have hK_convex : Convex ℝ K := convex_Icc _ _
  have hK_uniqueDiff : UniqueDiffOn ℝ K := uniqueDiffOn_Icc hmin_lt_max
  have hF_deriv : ∀ r ∈ K, HasDerivAt F 0 r := fun r hr =>
    isGeodesicOn_speedSq_hasDerivAt_zero (I := I) g hs (hIcc hr) hγ hγ_C1
  have hF_diffOn : DifferentiableOn ℝ F K := fun r hr =>
    (hF_deriv r hr).differentiableAt.differentiableWithinAt
  have hF_fderivWithin : ∀ r ∈ K, fderivWithin ℝ F K r = 0 := by
    intro r hr
    rw [(hF_deriv r hr).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (hK_uniqueDiff r hr)]
    simp
  have ht₀_K : t₀ ∈ K := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht₁_K : t₁ ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  exact hK_convex.is_const_of_fderivWithin_eq_zero hF_diffOn hF_fderivWithin
    ht₀_K ht₁_K

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] in
theorem maximalGeodesic_edist_le_speed_mul_time
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {s t : ℝ}
    (hst : s ≤ t)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1
      (Geodesic.Maximal.maximalGeodesic (I := I) g p v) (Set.Icc s t))
    (hSpeedBound : ∀ τ : ℝ,
      ‖mfderiv 𝓘(ℝ, ℝ) I (Geodesic.Maximal.maximalGeodesic (I := I) g p v) τ (1 : ℝ)‖ₑ
        ≤ ENNReal.ofReal (Real.sqrt ((g.inner p) v v))) :
    riemannianEDist I
        (Geodesic.Maximal.maximalGeodesic (I := I) g p v s)
        (Geodesic.Maximal.maximalGeodesic (I := I) g p v t) ≤
      ENNReal.ofReal (Real.sqrt ((g.inner p) v v) * (t - s)) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  set γ : ℝ → M := Geodesic.Maximal.maximalGeodesic (I := I) g p v with hγ_def
  set c : ℝ := Real.sqrt ((g.inner p) v v) with hc_def
  have hc_nonneg : (0 : ℝ) ≤ c := Real.sqrt_nonneg _
  have h_pathLen_le :
      pathELength I γ s t ≤ ENNReal.ofReal (c * (t - s)) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    have h_le :
        ∫⁻ τ in Set.Icc s t,
            (fun τ => ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ) τ
          ≤ ∫⁻ _ in Set.Icc s t, ENNReal.ofReal c := by
      refine MeasureTheory.setLIntegral_mono' measurableSet_Icc (fun τ _ => ?_)
      simpa [hγ_def, hc_def] using hSpeedBound τ
    have h_const :
        (∫⁻ _ in Set.Icc s t, ENNReal.ofReal c)
          = ENNReal.ofReal c * MeasureTheory.volume (Set.Icc s t) :=
      MeasureTheory.setLIntegral_const (Set.Icc s t) (ENNReal.ofReal c)
    have h_vol : MeasureTheory.volume (Set.Icc s t) = ENNReal.ofReal (t - s) :=
      Real.volume_Icc
    have h_mul :
        ENNReal.ofReal c * ENNReal.ofReal (t - s)
          = ENNReal.ofReal (c * (t - s)) :=
      (ENNReal.ofReal_mul hc_nonneg).symm
    calc
      ∫⁻ τ in Set.Icc s t, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ
          ≤ ∫⁻ _ in Set.Icc s t, ENNReal.ofReal c := h_le
      _ = ENNReal.ofReal c * MeasureTheory.volume (Set.Icc s t) := h_const
      _ = ENNReal.ofReal c * ENNReal.ofReal (t - s) := by rw [h_vol]
      _ = ENNReal.ofReal (c * (t - s)) := h_mul
  have h_dist_le :
      riemannianEDist I (γ s) (γ t) ≤ pathELength I γ s t :=
    riemannianEDist_le_pathELength (I := I) (γ := γ) (a := s) (b := t)
      hγ_smooth rfl rfl hst
  exact h_dist_le.trans h_pathLen_le

variable [CompleteSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [CompleteSpace M] in
theorem maximalGeodesic_cauchySeq_of_tendsto_sup
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {T : ℝ}
    {tₙ : ℕ → ℝ}
    (htₙ_lim : Tendsto tₙ atTop (𝓝 T))
    (hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I 1 (Geodesic.Maximal.maximalGeodesic (I := I) g p v))
    (hSpeedBound : ∀ τ : ℝ,
      ‖mfderiv 𝓘(ℝ, ℝ) I (Geodesic.Maximal.maximalGeodesic (I := I) g p v) τ (1 : ℝ)‖ₑ
        ≤ ENNReal.ofReal (Real.sqrt ((g.inner p) v v))) :
    CauchySeq (fun n => Geodesic.Maximal.maximalGeodesic (I := I) g p v (tₙ n)) := by
  set γ : ℝ → M := Geodesic.Maximal.maximalGeodesic (I := I) g p v with hγ_def
  set c : ℝ := Real.sqrt ((g.inner p) v v) with hc_def
  let C : ℝ≥0 := ⟨c, Real.sqrt_nonneg _⟩
  have hLip : LipschitzWith C γ := by
    intro s t
    rcases le_total s t with hst | hst
    · have h := maximalGeodesic_edist_le_speed_mul_time (I := I) g p v (s := s) (t := t)
        hst (hγ_smooth.contMDiffOn.mono (Set.subset_univ _)) hSpeedBound
      calc
        edist (γ s) (γ t) = riemannianEDist I (γ s) (γ t) :=
          IsRiemannianManifold.out (I := I) (γ s) (γ t)
        _ ≤ ENNReal.ofReal (c * (t - s)) := by
          simpa only [hγ_def, hc_def] using h
        _ = (C : ℝ≥0∞) * edist s t := by
          rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
          rw [show t - s = -(s - t) by ring]
          rw [ENNReal.coe_nnreal_eq]
          exact ENNReal.ofReal_mul C.2
    · have h := maximalGeodesic_edist_le_speed_mul_time (I := I) g p v (s := t) (t := s)
        hst (hγ_smooth.contMDiffOn.mono (Set.subset_univ _)) hSpeedBound
      calc
        edist (γ s) (γ t) = edist (γ t) (γ s) := edist_comm _ _
        _ = riemannianEDist I (γ t) (γ s) :=
          IsRiemannianManifold.out (I := I) (γ t) (γ s)
        _ ≤ ENNReal.ofReal (c * (s - t)) := by
          simpa only [hγ_def, hc_def] using h
        _ = (C : ℝ≥0∞) * edist s t := by
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
          rw [ENNReal.coe_nnreal_eq]
          exact ENNReal.ofReal_mul C.2
  have hcauchy := DifferentialGeometry.Topology.EMetricSpace.Cauchy.cauchySeq_comp_of_lipschitzOnWith
    (s := Set.univ) (fun x _ y _ => hLip x y) htₙ_lim (by simp)
  simpa only [hγ_def] using hcauchy
omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
 [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem exists_maximalGeodesic_limit_tangent_speed_eq
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p)
    {y : M} :
    ∃ w : TangentSpace I y,
      (g.inner y) w w = (g.inner p) v v := by
  have hfin_pos : 0 < Module.finrank ℝ E :=
    Nat.pos_of_ne_zero (NeZero.ne _)
  have hNT : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  obtain ⟨u, hu_ne⟩ : ∃ u : TangentSpace I y, u ≠ 0 :=
    ⟨(exists_ne (0 : E)).choose, (exists_ne (0 : E)).choose_spec⟩
  set r : ℝ := (g.inner p) v v with hr_def
  have hr_nn : 0 ≤ r := by
    rcases eq_or_ne v 0 with hv | hv
    · simp [hr_def, hv]
    · exact (g.pos p v hv).le
  have hc_pos : 0 < (g.inner y) u u := g.pos y u hu_ne
  have hc_nn : 0 ≤ (g.inner y) u u := hc_pos.le
  have hc_ne : (g.inner y) u u ≠ 0 := ne_of_gt hc_pos
  have hratio_nn : 0 ≤ r / (g.inner y) u u := div_nonneg hr_nn hc_nn
  set s : ℝ := Real.sqrt (r / (g.inner y) u u) with hs_def
  refine ⟨s • u, ?_⟩
  have step1 :
      (g.inner y) (s • u) (s • u) = s * s * (g.inner y) u u := by
    rw [map_smul (g.inner y), smul_apply,
        map_smul (g.inner y u), smul_eq_mul, smul_eq_mul]
    ring
  have hs_sq : s * s = r / (g.inner y) u u := by
    rw [hs_def]; exact Real.mul_self_sqrt hratio_nn
  rw [step1, hs_sq, div_mul_cancel₀ _ hc_ne]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem curve_edist_le_speed_mul_time
    {γ : ℝ → M} {s t c : ℝ}
    (hc_nonneg : 0 ≤ c) (hst : s ≤ t)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Icc s t))
    (hSpeedBound : ∀ τ ∈ Set.Icc s t,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c) :
    riemannianEDist I (γ s) (γ t) ≤ ENNReal.ofReal (c * (t - s)) := by
  have h := Manifold.riemannianEDist_le_of_curve_speed_bound hst hγ_smooth
    (fun τ hτ => hSpeedBound τ ⟨hτ.1.le, hτ.2.le⟩)
  simpa only [← ENNReal.ofReal_mul hc_nonneg] using h

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [CompleteSpace M] in
theorem curve_cauchy_speed
    {γ : ℝ → M} {a b c : ℝ} (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c) :
    Cauchy (Filter.map γ (nhdsWithin b (Set.Iio b))) := by
  let C : ℝ≥0 := ⟨c, hc_nonneg⟩
  have hLip : LipschitzOnWith C γ (Set.Ioo a b) := by
    intro s hs t ht
    rcases le_total s t with hst | hst
    · have hIcc : Set.Icc s t ⊆ Set.Ioo a b := fun τ hτ =>
        ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
      have h := curve_edist_le_speed_mul_time (I := I) (γ := γ) (s := s) (t := t) (c := c)
        hc_nonneg hst (hγ_smooth.mono hIcc) (fun τ hτ => hSpeedBound τ (hIcc hτ))
      calc
        edist (γ s) (γ t) = riemannianEDist I (γ s) (γ t) :=
          IsRiemannianManifold.out (I := I) (γ s) (γ t)
        _ ≤ ENNReal.ofReal (c * (t - s)) := h
        _ = (C : ℝ≥0∞) * edist s t := by
          rw [edist_dist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
          rw [show t - s = -(s - t) by ring]
          rw [ENNReal.coe_nnreal_eq]
          exact ENNReal.ofReal_mul C.2
    · have hIcc : Set.Icc t s ⊆ Set.Ioo a b := fun τ hτ =>
        ⟨lt_of_lt_of_le ht.1 hτ.1, lt_of_le_of_lt hτ.2 hs.2⟩
      have h := curve_edist_le_speed_mul_time (I := I) (γ := γ) (s := t) (t := s) (c := c)
        hc_nonneg hst (hγ_smooth.mono hIcc) (fun τ hτ => hSpeedBound τ (hIcc hτ))
      calc
        edist (γ s) (γ t) = edist (γ t) (γ s) := edist_comm _ _
        _ = riemannianEDist I (γ t) (γ s) :=
          IsRiemannianManifold.out (I := I) (γ t) (γ s)
        _ ≤ ENNReal.ofReal (c * (s - t)) := h
        _ = (C : ℝ≥0∞) * edist s t := by
          rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
          rw [ENNReal.coe_nnreal_eq]
          exact ENNReal.ofReal_mul C.2
  exact DifferentialGeometry.Topology.EMetricSpace.Cauchy.map_nhdsLT_of_lipschitzOnWith hab hLip

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem exists_curve_limit_of_bounded_speed
    {γ : ℝ → M} {a b c : ℝ} (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c) :
    ∃ y : M, Tendsto γ (nhdsWithin b (Set.Iio b))
      (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace y) := by
  have : (nhdsWithin b (Set.Iio b)).NeBot := nhdsLT_neBot b
  exact cauchy_map_iff_exists_tendsto.mp
    (curve_cauchy_speed (I := I) hab hc_nonneg hγ_smooth hSpeedBound)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [CompleteSpace M] in
theorem curve_lim_of_compact
    {γ : ℝ → M} {a b c : ℝ} {K : Set M}
    (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hK : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace K)
    (hγK : ∀ᶠ t in nhdsWithin b (Set.Iio b), γ t ∈ K) :
    ∃ y ∈ K, Tendsto γ (nhdsWithin b (Set.Iio b))
      (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace y) := by
  have hcauchy := curve_cauchy_speed (I := I) hab hc_nonneg hγ_smooth hSpeedBound
  exact hK.isComplete _ hcauchy (by
    rw [le_principal_iff, mem_map]
    exact hγK)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
 [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [CompleteSpace M] in
theorem eventually_mem_nhds_of_tendsto_riemannianEDist
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    {α : Type*} {l : Filter α} {f : α → M} {p : M} {s : Set M} (hs : s ∈ 𝓝 p)
    (h : Tendsto (fun a => riemannianEDist I p (f a)) l (𝓝 (0 : ℝ≥0∞))) :
    ∀ᶠ a in l, f a ∈ s := by
  have : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have : RegularSpace M := inferInstance
  obtain ⟨c, c_pos, hc⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I hs
  have hIio : Set.Iio c ∈ 𝓝 (0 : ℝ≥0∞) := Iio_mem_nhds c_pos
  have hev : ∀ᶠ a in l, riemannianEDist I p (f a) < c := h hIio
  filter_upwards [hev] with a ha
  exact hc ha

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace M] in
theorem tendsto_riemannianEDist_of_tendsto_metric_nhds
    {α : Type*} {l : Filter α} {f : α → M} {p : M}
    (h : Tendsto f l (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace p)) :
    Tendsto (fun a => riemannianEDist I p (f a)) l (𝓝 (0 : ℝ≥0∞)) := by
  rw [EMetric.tendsto_nhds] at h
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [h ε hε] with a ha
  rw [IsRiemannianManifold.out (I := I) (f a) p, riemannianEDist_comm] at ha
  exact ha.le

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
 [CompleteSpace M] in
theorem eventually_mem_nhds_of_tendsto_metric_nhds
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    {α : Type*} {l : Filter α} {f : α → M} {p : M} {s : Set M} (hs : s ∈ 𝓝 p)
    (h : Tendsto f l (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace p)) :
    ∀ᶠ a in l, f a ∈ s := by
  exact eventually_mem_nhds_of_tendsto_riemannianEDist (I := I) hs
    (tendsto_riemannianEDist_of_tendsto_metric_nhds (I := I) h)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
 [CompleteSpace M] in
theorem tendsto_nhds_of_tendsto_metric_nhds
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    {α : Type*} {l : Filter α} {f : α → M} {p : M}
    (h : Tendsto f l (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace p)) :
    Tendsto f l (𝓝 p) := by
  rw [tendsto_nhds]
  intro s hs hps
  exact eventually_mem_nhds_of_tendsto_metric_nhds (I := I) (hs.mem_nhds hps) h




end DifferentialGeometry.Geometry.Comparison.HopfRinow

section

set_option autoImplicit false

noncomputable section

open Set

namespace Metric

variable {X : Type*} [MetricSpace X]

private theorem exists_short_curve_of_approx_segment
    (hX : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → X,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ a, a ∈ Icc (0 : ℝ) 1 → ∀ b, b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    {p q : X} {R : ℝ} (hR : dist p q < R) :
    ∀ ε : ℝ, 0 < ε → ∃ c : unitInterval → X,
      Continuous c ∧ c 0 = p ∧ c 1 = q ∧
      (∀ t, c t ∈ closedBall p R) ∧
      eVariationOn c univ < ENNReal.ofReal (dist p q + ε) := by
  intro ε hε
  let δ : ℝ := min (ε / 2) ((R - dist p q) / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hR))
  obtain ⟨γ, hγcont, hγ0, hγ1, hγdist⟩ := hX p q δ hδ
  let c : unitInterval → X := fun t => γ t
  have hc : Continuous c := hγcont.comp continuous_subtype_val
  let P : Path p q :=
    { toFun := c
      continuous_toFun := hc
      source' := hγ0
      target' := hγ1 }
  have hPext (t : Icc (0 : ℝ) 1) : P.extend t = γ t := by
    rw [Path.extend_apply P t.property]
    rfl
  have hvarIcc : eVariationOn P.extend (Icc (0 : ℝ) 1) ≤
      ENNReal.ofReal (dist p q + δ) := by
    let C : ℝ := dist p q + δ
    have hC : 0 ≤ C := by positivity
    have hvmono : Monotone fun t : ℝ => t * C := by
      intro x y hxy
      exact mul_le_mul_of_nonneg_right hxy hC
    have hvarv : eVariationOn (fun t : ℝ => t * C) (Icc (0 : ℝ) 1) =
        ENNReal.ofReal C := by
      have h := (hvmono.monotoneOn univ).eVariationOn_eq
        (a := (0 : ℝ)) (b := 1) (mem_univ 0) (mem_univ 1)
      simpa only [univ_inter, zero_mul, one_mul, sub_zero] using h
    have hle : eVariationOn P.extend (Icc (0 : ℝ) 1) ≤
        eVariationOn (fun t : ℝ => t * C) (Icc (0 : ℝ) 1) := by
      apply DifferentialGeometry.Analysis.eVariationOn_le_of_dist_le
        (f := P.extend) (ν := fun t : ℝ => t * C) (s := Icc (0 : ℝ) 1)
      intro x hx y hy
      have hxext : P.extend x = γ x := by
        simpa only using hPext ⟨x, hx⟩
      have hyext : P.extend y = γ y := by
        simpa only using hPext ⟨y, hy⟩
      rw [hxext, hyext]
      rcases le_total x y with hxy | hyx
      · have hdistv : dist (x * C) (y * C) = y * C - x * C := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr
            (mul_le_mul_of_nonneg_right hxy hC))]
          ring
        rw [hdistv]
        calc
          dist (γ x) (γ y) ≤ (y - x) * C := hγdist x hx y hy hxy
          _ = y * C - x * C := by ring
      · have hdistv : dist (x * C) (y * C) = x * C - y * C := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
            (mul_le_mul_of_nonneg_right hyx hC))]
        rw [dist_comm (γ x) (γ y), hdistv]
        calc
          dist (γ y) (γ x) ≤ (x - y) * C := hγdist y hy x hx hyx
          _ = x * C - y * C := by ring
    exact hle.trans_eq hvarv
  have hvar : eVariationOn c univ = eVariationOn P.extend (Icc (0 : ℝ) 1) := by
    rw [Path.eVariationOn_extend P]
    rfl
  refine ⟨c, hc, hγ0, hγ1, ?_, ?_⟩
  · intro t
    have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨t.property.1, t.property.2⟩
    have hd : dist (γ 0) (γ t) ≤ (t : ℝ) * (dist p q + δ) := by
      simpa only [sub_zero] using hγdist 0 (by norm_num) t ht t.property.1
    have htle : (t : ℝ) * (dist p q + δ) ≤ dist p q + δ := by
      calc
        (t : ℝ) * (dist p q + δ) ≤ 1 * (dist p q + δ) :=
          mul_le_mul_of_nonneg_right t.property.2 (by positivity)
        _ = dist p q + δ := one_mul _
    have hδR : dist p q + δ ≤ (dist p q + R) / 2 := by
      dsimp only [δ]
      have hmin : min (ε / 2) ((R - dist p q) / 2) ≤ (R - dist p q) / 2 := min_le_right _ _
      linarith
    have hmid : (dist p q + R) / 2 < R := by linarith
    have hlt : dist (γ 0) (γ t) < R :=
      lt_of_le_of_lt (le_trans hd htle) (hδR.trans_lt hmid)
    rw [hγ0] at hlt
    simpa only [c, dist_comm] using (Metric.mem_closedBall'.mpr hlt.le)
  · calc
      eVariationOn c univ = eVariationOn P.extend (Icc (0 : ℝ) 1) := hvar
      _ ≤ ENNReal.ofReal (dist p q + δ) := hvarIcc
      _ < ENNReal.ofReal (dist p q + ε) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < dist p q + ε)).mpr (by
          dsimp only [δ]
          linarith [min_le_left (ε / 2) ((R - dist p q) / 2)])

theorem exists_isometric_segment_of_isCompact_closedBall
    (hX : ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ → X,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ a, a ∈ Icc (0 : ℝ) 1 → ∀ b, b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    (p q : X) {R : ℝ} (hR : dist p q < R)
    (hcompact : IsCompact (closedBall p R)) :
    ∃ γ : ℝ → X, γ 0 = p ∧ γ (dist p q) = q ∧
      ∀ s ∈ Icc 0 (dist p q), ∀ t ∈ Icc 0 (dist p q),
        dist (γ s) (γ t) = |s - t| := by
  by_cases hpq : p = q
  · subst q
    refine ⟨fun _ => p, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [dist_self] at hs ht
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [hs0, ht0, dist_self, sub_self, abs_zero]
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have hseg := Metric.exists_metric_segment_of_compact_arbitrarily_short_curves
    hcompact (exists_short_curve_of_approx_segment hX hR)
  obtain ⟨f, hfcont, hf0, hf1, hfmem, hfiso⟩ := hseg
  let g : Icc (0 : ℝ) (dist p q) → X := fun t =>
    f ⟨t.1 / dist p q, by
      constructor
      · exact div_nonneg t.2.1 hd.le
      · exact (div_le_one hd).mpr t.2.2⟩
  let γ : ℝ → X := IccExtend hd.le g
  have hγ0 : γ 0 = p := by
    change IccExtend hd.le g 0 = p
    rw [IccExtend_of_mem (h := hd.le) (f := g) (x := (0 : ℝ))
      (hx := show (0 : ℝ) ∈ Icc 0 (dist p q) from ⟨le_rfl, hd.le⟩)]
    dsimp only [g]
    have h0 : (⟨0 / dist p q, by
        constructor
        · exact div_nonneg (le_refl (0 : ℝ)) hd.le
        · exact (div_le_one hd).mpr hd.le⟩ : unitInterval) = 0 := by
      apply Subtype.ext
      norm_num
    rw [h0]
    exact hf0
  have hγend : γ (dist p q) = q := by
    change IccExtend hd.le g (dist p q) = q
    rw [IccExtend_of_mem (h := hd.le) (f := g) (x := dist p q)
      (hx := show dist p q ∈ Icc 0 (dist p q) from ⟨hd.le, le_rfl⟩)]
    dsimp only [g]
    have h1 : (⟨dist p q / dist p q, by
        constructor
        · exact div_nonneg hd.le hd.le
        · exact (div_le_one hd).mpr le_rfl⟩ : unitInterval) = 1 := by
      apply Subtype.ext
      norm_num [hd.ne']
    rw [h1]
    exact hf1
  refine ⟨γ, hγ0, hγend, ?_⟩
  intro s hs t ht
  change dist (IccExtend hd.le g s) (IccExtend hd.le g t) = |s - t|
  rw [IccExtend_of_mem (h := hd.le) (f := g) (x := s) (hx := hs),
    IccExtend_of_mem (h := hd.le) (f := g) (x := t) (hx := ht)]
  dsimp only [g]
  calc
    dist (f ⟨s / dist p q, ⟨div_nonneg hs.1 hd.le,
        (div_le_one hd).mpr hs.2⟩⟩)
      (f ⟨t / dist p q, ⟨div_nonneg ht.1 hd.le,
        (div_le_one hd).mpr ht.2⟩⟩) =
        dist p q * dist (⟨s / dist p q, ⟨div_nonneg hs.1 hd.le,
          (div_le_one hd).mpr hs.2⟩⟩ : unitInterval)
          ⟨t / dist p q, ⟨div_nonneg ht.1 hd.le,
            (div_le_one hd).mpr ht.2⟩⟩ := hfiso _ _
    _ = dist p q * (|s - t| / dist p q) := by
      congr 1
      change dist (s / dist p q) (t / dist p q) = |s - t| / dist p q
      rw [Real.dist_eq]
      have h : s / dist p q - t / dist p q = (s - t) / dist p q := by
        field_simp [hd.ne']
      rw [h, abs_div, abs_of_pos hd]
    _ = |s - t| := by field_simp [hd.ne']


end Metric

end

end
