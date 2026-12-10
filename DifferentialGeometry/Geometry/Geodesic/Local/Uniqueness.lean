module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import DifferentialGeometry.Geometry.Geodesic.Local.Existence
public import Mathlib.Analysis.ODE.Gronwall
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Chart.Transition

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff NNReal

namespace DifferentialGeometry.Geometry.Geodesic


namespace Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Operator

section ChartFixedUniqueness

variable [I.Boundaryless] [CompleteSpace E]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
    {g : SmoothRiemannianMetric I M} {α : M} {t₀ : ℝ}
    {f₁ f₂ : ℝ → TangentBundle I M}
    (hα_source : (f₁ t₀).proj ∈ (chartAt H α).source)
    (hf₁ : IsMIntegralCurveAt f₁ (Equation.geodesicVectorFieldChart (I := I) g α) t₀)
    (hf₂ : IsMIntegralCurveAt f₂ (Equation.geodesicVectorFieldChart (I := I) g α) t₀)
    (h0 : f₁ t₀ = f₂ t₀) :
    f₁ =ᶠ[𝓝 t₀] f₂ := by
  have hsmooth_inf :
      ContMDiffAt I.tangent I.tangent.tangent ∞
        (fun p : TangentBundle I M =>
          (⟨p, Equation.geodesicVectorFieldChart (I := I) g α p⟩ :
            TangentBundle I.tangent (TangentBundle I M)))
        (f₁ t₀) :=
    Equation.geodesicVectorFieldChart_contMDiffAt (I := I) g α
      (p₀ := f₁ t₀) hα_source
  have hsmooth1 :
      ContMDiffAt I.tangent I.tangent.tangent 1
        (fun p : TangentBundle I M =>
          (⟨p, Equation.geodesicVectorFieldChart (I := I) g α p⟩ :
            TangentBundle I.tangent (TangentBundle I M)))
        (f₁ t₀) :=
    hsmooth_inf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  exact
    isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
      (I := I.tangent) (M := TangentBundle I M)
      (v := Equation.geodesicVectorFieldChart (I := I) g α)
      (γ := f₁) (γ' := f₂) (t₀ := t₀)
      hsmooth1 hf₁ hf₂ h0

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem projectCurve_eventuallyEq_of_isMIntegralCurveAt_geodesicVectorFieldChart
    {g : SmoothRiemannianMetric I M} {α : M} {t₀ : ℝ}
    {f₁ f₂ : ℝ → TangentBundle I M}
    (hα_source : (f₁ t₀).proj ∈ (chartAt H α).source)
    (hf₁ : IsMIntegralCurveAt f₁ (Equation.geodesicVectorFieldChart (I := I) g α) t₀)
    (hf₂ : IsMIntegralCurveAt f₂ (Equation.geodesicVectorFieldChart (I := I) g α) t₀)
    (h0 : f₁ t₀ = f₂ t₀) :
    projectCurve (I := I) f₁ =ᶠ[𝓝 t₀] projectCurve (I := I) f₂ := by
  have heq :=
    isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
      (I := I) (g := g) (α := α) (t₀ := t₀)
      (f₁ := f₁) (f₂ := f₂) hα_source hf₁ hf₂ h0
  refine heq.mono ?_
  intro t ht
  simp [projectCurve, ht]

end ChartFixedUniqueness

section GeodesicUniqueness

variable [I.Boundaryless] [CompleteSpace E]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicAt_eventuallyEq
    {g : SmoothRiemannianMetric I M} {γ₁ γ₂ : ℝ → M} {α : M} {t₀ : ℝ}
    {f₁ f₂ : ℝ → TangentBundle I M}
    (hα_source : γ₁ t₀ ∈ (chartAt H α).source)
    (hproj₁ : ∀ t, (f₁ t).proj = γ₁ t)
    (hproj₂ : ∀ t, (f₂ t).proj = γ₂ t)
    (hf₁ : IsMIntegralCurveAt f₁ (Equation.geodesicVectorFieldChart (I := I) g α) t₀)
    (hf₂ : IsMIntegralCurveAt f₂ (Equation.geodesicVectorFieldChart (I := I) g α) t₀)
    (h0 : f₁ t₀ = f₂ t₀) :
    γ₁ =ᶠ[𝓝 t₀] γ₂ := by
  have hα_source' : (f₁ t₀).proj ∈ (chartAt H α).source := by
    rw [hproj₁ t₀]; exact hα_source
  have hproj_eq :=
    projectCurve_eventuallyEq_of_isMIntegralCurveAt_geodesicVectorFieldChart
      (I := I) (g := g) (α := α) (t₀ := t₀)
      (f₁ := f₁) (f₂ := f₂) hα_source' hf₁ hf₂ h0
  refine hproj_eq.mono ?_
  intro t ht
  rw [projectCurve_apply, projectCurve_apply] at ht
  rw [← hproj₁ t, ← hproj₂ t]; exact ht

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicAt_eventuallyEq_of_lift_eq
    {g : SmoothRiemannianMetric I M} {γ₁ γ₂ : ℝ → M} {t₀ : ℝ}
    {f₁ f₂ : ℝ → TangentBundle I M}
    (hproj₁ : ∀ t, (f₁ t).proj = γ₁ t)
    (hproj₂ : ∀ t, (f₂ t).proj = γ₂ t)
    (hf₁ : IsMIntegralCurveAt f₁
      (Equation.geodesicVectorFieldChart (I := I) g (γ₁ t₀)) t₀)
    (hf₂ : IsMIntegralCurveAt f₂
      (Equation.geodesicVectorFieldChart (I := I) g (γ₁ t₀)) t₀)
    (h0 : f₁ t₀ = f₂ t₀) :
    γ₁ =ᶠ[𝓝 t₀] γ₂ :=
  isGeodesicAt_eventuallyEq (I := I) (g := g) (γ₁ := γ₁) (γ₂ := γ₂)
    (α := γ₁ t₀) (t₀ := t₀) (f₁ := f₁) (f₂ := f₂)
    (mem_chart_source H (γ₁ t₀)) hproj₁ hproj₂ hf₁ hf₂ h0

end GeodesicUniqueness

section FixedChartUniqueness

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity_uniq
    (g : SmoothRiemannianMetric I M) (y : M) {γ : ℝ → M} {t : ℝ}
    (hγ_cont : ContinuousAt γ t)
    (hy : γ t ∈ (chartAt H y).source)
    (h : Equation.HasGeodesicEquationAt (I := I) g γ t) :
    HasDerivAt (deriv (chartCurve (I := I) y γ))
      (- Equation.chartChristoffelContraction (I := I) g y
          (deriv (chartCurve (I := I) y γ) t)
          (deriv (chartCurve (I := I) y γ) t)
          (chartCurve (I := I) y γ t)) t := by
  classical
  set α : M := γ t with hα_def
  set x : E := chartCurve (I := I) α γ t with hx_def
  obtain ⟨-, v, a, hv0, hev0, ha0, hgeo⟩ := h
  have hwdef : Equation.chartLocalCurve (I := I) γ t = chartCurve (I := I) α γ := by
    funext s; rw [Equation.chartLocalCurve_def, hα_def, Connection.ParallelTransport.chartCurve_def]
  rw [hwdef] at hv0 hev0 ha0
  have hα_source : γ t ∈ (chartAt H α).source := by
    rw [hα_def]; exact mem_chart_source H (γ t)
  have hx_source : x ∈ Chart.chartTransitionSource (I := I) α y :=
    Chart.extChartAt_mem_chartTransitionSource (I := I) α y hα_source hy
  have hx_eq : x = extChartAt I (γ t) (γ t) := by rw [hx_def, Connection.ParallelTransport.chartCurve_def, hα_def]
  have hboth_nhds : (fun s => γ s) ⁻¹'
      ((chartAt H α).source ∩ (chartAt H y).source) ∈ 𝓝 t :=
    hγ_cont.preimage_mem_nhds
      (((chartAt H α).open_source.inter (chartAt H y).open_source).mem_nhds ⟨hα_source, hy⟩)
  set u : ℝ → E := chartCurve (I := I) y γ with hu_def
  set w : ℝ → E := chartCurve (I := I) α γ with hw_def
  have hwt : w t = x := by rw [hw_def, hx_def]
  have hcurve_eq : u =ᶠ[𝓝 t]
      (fun s => Chart.chartTransitionMap (I := I) α y (w s)) := by
    filter_upwards [hboth_nhds] with s hs
    obtain ⟨hsα, _hsy⟩ := hs
    rw [hu_def, hw_def, Connection.ParallelTransport.chartCurve_def, Connection.ParallelTransport.chartCurve_def]
    exact (Chart.chartTransitionMap_apply_extChartAt (I := I) α y hsα).symm
  have hTdiff : ∀ {z : E}, z ∈ Chart.chartTransitionSource (I := I) α y →
      DifferentiableAt ℝ (Chart.chartTransitionMap (I := I) α y) z :=
    fun hz => Chart.chartTransitionMap_differentiableAt (I := I) α y hz
  have hu_hasDerivAt_ev : ∀ᶠ s in 𝓝 t,
      HasDerivAt u (Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) s := by
    filter_upwards [hev0, hboth_nhds, hcurve_eq.eventually_nhds] with s hs hs_both hs_eq
    have hws_source : w s ∈ Chart.chartTransitionSource (I := I) α y := by
      rw [hw_def, Connection.ParallelTransport.chartCurve_def]
      exact Chart.extChartAt_mem_chartTransitionSource (I := I) α y hs_both.1 hs_both.2
    have hcomp : HasDerivAt
        (fun r => Chart.chartTransitionMap (I := I) α y (w r))
        (Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) s := by
      have := (hTdiff hws_source).hasFDerivAt.comp_hasDerivAt s hs
      change HasDerivAt
        (fun r => Chart.chartTransitionMap (I := I) α y (w r))
        (Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) s at this
      exact this
    exact hcomp.congr_of_eventuallyEq hs_eq
  have hdw_t : deriv w t = v := hv0.deriv
  have hu_deriv_t : HasDerivAt u (Chart.chartTransitionAt (I := I) α y x v) t := by
    have h0 := hu_hasDerivAt_ev.self_of_nhds
    rwa [hwt, hdw_t] at h0
  have hderiv_u_t : deriv u t = Chart.chartTransitionAt (I := I) α y x v := hu_deriv_t.deriv
  have hderiv_u_ev : (fun s => deriv u s) =ᶠ[𝓝 t]
      (fun s => Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) := by
    filter_upwards [hu_hasDerivAt_ev] with s hds
    exact hds.deriv
  have hAdiff : DifferentiableAt ℝ
      (fun z => (Chart.chartTransitionAt (I := I) α y z : E →L[ℝ] E)) x := by
    have h_open : IsOpen (Chart.chartTransitionSource (I := I) α y) :=
      Chart.chartTransitionSource_isOpen (I := I) α y
    exact ((Chart.chartTransitionAt_smooth (I := I) α y).contDiffAt
      (h_open.mem_nhds hx_source)).differentiableAt (by simp)
  have hAdiff_wt : DifferentiableAt ℝ
      (fun z => (Chart.chartTransitionAt (I := I) α y z : E →L[ℝ] E)) (w t) := by
    rw [hwt]; exact hAdiff
  have hcA : HasDerivAt
      (fun s => (Chart.chartTransitionAt (I := I) α y (w s) : E →L[ℝ] E))
      ((fderiv ℝ (fun z => Chart.chartTransitionAt (I := I) α y z) x) v) t := by
    have hc0 := hAdiff_wt.hasFDerivAt.comp_hasDerivAt t hv0
    rw [hwt] at hc0
    exact hc0
  have hVderiv : HasDerivAt
      (fun s => Chart.chartTransitionAt (I := I) α y (w s) (deriv w s))
      (((fderiv ℝ (fun z => Chart.chartTransitionAt (I := I) α y z) x) v) v
        + Chart.chartTransitionAt (I := I) α y x a) t := by
    have hclm := hcA.clm_apply ha0
    rw [hwt, hdw_t] at hclm
    exact hclm
  have hUderiv : HasDerivAt (deriv u)
      (((fderiv ℝ (fun z => Chart.chartTransitionAt (I := I) α y z) x) v) v
        + Chart.chartTransitionAt (I := I) α y x a) t :=
    hVderiv.congr_of_eventuallyEq hderiv_u_ev
  have hfoot :
      ((fderiv ℝ (fun z => Chart.chartTransitionAt (I := I) α y z) x) v) v =
        Chart.chartTransitionAt (I := I) α y x
          (Connection.MetricCompatibility.Chart.chartTransitionSecondDerivCorrection (I := I) α y v v x) :=
    Connection.MetricCompatibility.Chart.fderiv_chartTransitionAt_apply_eq_pushCorrection (I := I) α y hx_source v v
  have htransform :
      Equation.chartChristoffelContraction (I := I) g α v v x =
        Chart.chartTransitionAt (I := I) y α (Chart.chartTransitionMap (I := I) α y x)
            (Equation.chartChristoffelContraction (I := I) g y
              (Chart.chartTransitionAt (I := I) α y x v)
              (Chart.chartTransitionAt (I := I) α y x v)
              (Chart.chartTransitionMap (I := I) α y x))
          + Connection.MetricCompatibility.Chart.chartTransitionSecondDerivCorrection (I := I) α y v v x := by
    rw [hx_eq]
    exact Connection.MetricCompatibility.Chart.chartChristoffelContraction_transform (I := I) g α y hα_source hy v v
  have hu_t : u t = Chart.chartTransitionMap (I := I) α y x := by
    have hxα : x = extChartAt I α (γ t) := by rw [hx_def, hw_def, Connection.ParallelTransport.chartCurve_def]
    rw [hu_def, Connection.ParallelTransport.chartCurve_def, hxα]
    exact (Chart.chartTransitionMap_apply_extChartAt (I := I) α y hα_source).symm
  have hu'_t : deriv u t = Chart.chartTransitionAt (I := I) α y x v := hderiv_u_t
  have hDcollapse :
      ((fderiv ℝ (fun z => Chart.chartTransitionAt (I := I) α y z) x) v) v
        + Chart.chartTransitionAt (I := I) α y x a
        = - Equation.chartChristoffelContraction (I := I) g y
            (deriv u t) (deriv u t) (u t) := by
    have ha_eq : a = - Equation.chartChristoffelContraction (I := I) g α v v x := by
      rw [hx_eq]; exact eq_neg_of_add_eq_zero_left hgeo
    rw [hfoot, ha_eq, map_neg, ← sub_eq_add_neg, ← map_sub]
    have hsub :
        Connection.MetricCompatibility.Chart.chartTransitionSecondDerivCorrection (I := I) α y v v x -
            Equation.chartChristoffelContraction (I := I) g α v v x =
          - Chart.chartTransitionAt (I := I) y α (Chart.chartTransitionMap (I := I) α y x)
              (Equation.chartChristoffelContraction (I := I) g y
                (Chart.chartTransitionAt (I := I) α y x v)
                (Chart.chartTransitionAt (I := I) α y x v)
                (Chart.chartTransitionMap (I := I) α y x)) := by
      rw [htransform]; abel
    rw [hsub, map_neg]
    have hinv := Chart.chartTransitionAt_reverse_comp (I := I) α y hx_source
    have hid := congrArg (fun L : E →L[ℝ] E => L
        (Equation.chartChristoffelContraction (I := I) g y
          (Chart.chartTransitionAt (I := I) α y x v)
          (Chart.chartTransitionAt (I := I) α y x v)
          (Chart.chartTransitionMap (I := I) α y x))) hinv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
    rw [hid, hu_t, hu'_t]
  rw [hDcollapse] at hUderiv
  exact hUderiv

omit [NeZero (Module.finrank ℝ E)] in
theorem hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt_uniq
    (g : SmoothRiemannianMetric I M) (y : M) {γ : ℝ → M} {t : ℝ}
    (hγ_cont : ContinuousAt γ t)
    (hy : γ t ∈ (chartAt H y).source)
    (h : Equation.HasGeodesicEquationAt (I := I) g γ t) :
    ∀ᶠ s in nhds t,
      HasDerivAt (chartCurve (I := I) y γ) (deriv (chartCurve (I := I) y γ) s) s := by
  classical
  set α : M := γ t with hα_def
  obtain ⟨-, v, a, hv0, hev0, ha0, hgeo⟩ := h
  have hwdef : Equation.chartLocalCurve (I := I) γ t = chartCurve (I := I) α γ := by
    funext s; rw [Equation.chartLocalCurve_def, hα_def, Connection.ParallelTransport.chartCurve_def]
  rw [hwdef] at hev0
  have hα_source : γ t ∈ (chartAt H α).source := by
    rw [hα_def]; exact mem_chart_source H (γ t)
  have hboth_nhds : (fun s => γ s) ⁻¹'
      ((chartAt H α).source ∩ (chartAt H y).source) ∈ 𝓝 t :=
    hγ_cont.preimage_mem_nhds
      (((chartAt H α).open_source.inter (chartAt H y).open_source).mem_nhds ⟨hα_source, hy⟩)
  set u : ℝ → E := chartCurve (I := I) y γ with hu_def
  set w : ℝ → E := chartCurve (I := I) α γ with hw_def
  have hcurve_eq : u =ᶠ[𝓝 t]
      (fun s => Chart.chartTransitionMap (I := I) α y (w s)) := by
    filter_upwards [hboth_nhds] with s hs
    obtain ⟨hsα, _hsy⟩ := hs
    rw [hu_def, hw_def, Connection.ParallelTransport.chartCurve_def, Connection.ParallelTransport.chartCurve_def]
    exact (Chart.chartTransitionMap_apply_extChartAt (I := I) α y hsα).symm
  have hTdiff : ∀ {z : E}, z ∈ Chart.chartTransitionSource (I := I) α y →
      DifferentiableAt ℝ (Chart.chartTransitionMap (I := I) α y) z :=
    fun hz => Chart.chartTransitionMap_differentiableAt (I := I) α y hz
  have hu_hasDerivAt_ev : ∀ᶠ s in 𝓝 t,
      HasDerivAt u (Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) s := by
    filter_upwards [hev0, hboth_nhds, hcurve_eq.eventually_nhds] with s hs hs_both hs_eq
    have hws_source : w s ∈ Chart.chartTransitionSource (I := I) α y := by
      rw [hw_def, Connection.ParallelTransport.chartCurve_def]
      exact Chart.extChartAt_mem_chartTransitionSource (I := I) α y hs_both.1 hs_both.2
    have hcomp : HasDerivAt
        (fun r => Chart.chartTransitionMap (I := I) α y (w r))
        (Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) s := by
      have := (hTdiff hws_source).hasFDerivAt.comp_hasDerivAt s hs
      change HasDerivAt
        (fun r => Chart.chartTransitionMap (I := I) α y (w r))
        (Chart.chartTransitionAt (I := I) α y (w s) (deriv w s)) s at this
      exact this
    exact hcomp.congr_of_eventuallyEq hs_eq
  filter_upwards [hu_hasDerivAt_ev] with s hs
  rw [hs.deriv]; exact hs

end FixedChartUniqueness

section ChartPhaseSmoothness

variable [I.Boundaryless]

private def uniqChartPhaseVF (g : SmoothRiemannianMetric I M) (α : M) : E × E → E × E :=
  fun z => (z.2, - Equation.chartChristoffelContraction (I := I) g α z.2 z.2 z.1)

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma uniqChartPhaseVF_apply (g : SmoothRiemannianMetric I M) (α : M)
    (z : E × E) :
    uniqChartPhaseVF (I := I) g α z =
      (z.2, - Equation.chartChristoffelContraction (I := I) g α z.2 z.2 z.1) := rfl


variable [I.Boundaryless]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma contDiffOn_chartChristoffelContraction_scalarCoeff
    (g : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun z : E × E =>
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z.1 *
            Equation.chartCoord (E := E) i z.2 *
            Equation.chartCoord (E := E) j z.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
  classical
  refine ContDiffOn.sum (fun i _ => ?_)
  refine ContDiffOn.sum (fun j _ => ?_)
  have hΓ : ContDiffOn ℝ ∞
      (fun z : E × E => Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
    have hbase : ContDiffOn ℝ ∞ (Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k)
        (interior (extChartAt I α).target) :=
      chartChristoffel_contDiffOn_interior (I := I) g α i j k
    have hfst : ContDiff ℝ ∞ (Prod.fst : E × E → E) := contDiff_fst
    have hmapsto : MapsTo (Prod.fst : E × E → E)
        ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
        (interior (extChartAt I α).target) :=
      fun _ hp => hp.1
    exact hbase.comp hfst.contDiffOn hmapsto
  have hCLM_i : ContDiff ℝ ∞ (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap) :=
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.contDiff
  have hCLM_j : ContDiff ℝ ∞ (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap) :=
    ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap.contDiff
  have hsnd : ContDiff ℝ ∞ (Prod.snd : E × E → E) := contDiff_snd
  have hci : ContDiffOn ℝ ∞
      (fun z : E × E => Equation.chartCoord (E := E) i z.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    (hCLM_i.comp hsnd).contDiffOn
  have hcj : ContDiffOn ℝ ∞
      (fun z : E × E => Equation.chartCoord (E := E) j z.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    (hCLM_j.comp hsnd).contDiffOn
  exact (hΓ.mul hci).mul hcj

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
lemma contDiffOn_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContDiffOn ℝ ∞
      (fun z : E × E => Equation.chartChristoffelContraction (I := I) g α z.2 z.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
  classical
  unfold Equation.chartChristoffelContraction
  refine ContDiffOn.sum (fun k _ => ?_)
  have hscalar :=
    contDiffOn_chartChristoffelContraction_scalarCoeff (I := I) g α k
  have hconst : ContDiffOn ℝ ∞
      (fun _ : E × E => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_const
  exact hscalar.smul hconst

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem uniqChartPhaseVF_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContDiffOn ℝ ∞ (uniqChartPhaseVF (I := I) g α)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
  have hfst : ContDiffOn ℝ ∞ (fun z : E × E => z.2)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    contDiff_snd.contDiffOn
  have hΓ : ContDiffOn ℝ ∞
      (fun z : E × E => Equation.chartChristoffelContraction (I := I) g α z.2 z.2 z.1)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    contDiffOn_chartChristoffelContraction (I := I) g α
  exact hfst.prodMk hΓ.neg

end ChartPhaseSmoothness

section ChartPhaseODE

variable [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
private theorem chartPhase_eventually_of_geodesicOn_uniq
    (g : SmoothRiemannianMetric I M) (q : M) {γ : ℝ → M} {O : Set ℝ} {t : ℝ}
    (hO_open : IsOpen O) (htO : t ∈ O)
    (hγ_cont : ContinuousOn γ O)
    (hsrc : ∀ s ∈ O, γ s ∈ (chartAt H q).source)
    (hgeo : ∀ s ∈ O, Equation.HasGeodesicEquationAt (I := I) g γ s) :
    ∀ᶠ s in 𝓝 t,
      HasDerivAt (fun r => (chartCurve (I := I) q γ r, deriv (chartCurve (I := I) q γ) r))
        (uniqChartPhaseVF (I := I) g q
          (chartCurve (I := I) q γ s, deriv (chartCurve (I := I) q γ) s)) s ∧
      (chartCurve (I := I) q γ s, deriv (chartCurve (I := I) q γ) s)
        ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) := by
  classical
  set w : ℝ → E := chartCurve (I := I) q γ with hw_def
  have hO_nhds : O ∈ 𝓝 t := hO_open.mem_nhds htO
  have hsrc_ev : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H q).source := by
    filter_upwards [hO_nhds] with s hs; exact hsrc s hs
  have hγ_contAt : ContinuousAt γ t :=
    (hγ_cont t htO).continuousAt hO_nhds
  have hev_first : ∀ᶠ s in 𝓝 t, HasDerivAt w (deriv w s) s :=
    Local.hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt_uniq (I := I) g q
      hγ_contAt (hsrc t htO) (hgeo t htO)
  have hgeo_ev : ∀ᶠ s in 𝓝 t, Equation.HasGeodesicEquationAt (I := I) g γ s := by
    filter_upwards [hO_nhds] with s hs; exact hgeo s hs
  have hcontAt_ev : ∀ᶠ s in 𝓝 t, ContinuousAt γ s := by
    filter_upwards [hO_nhds] with s hs
    exact (hγ_cont s hs).continuousAt (hO_open.mem_nhds hs)
  have hev_second : ∀ᶠ s in 𝓝 t,
      HasDerivAt (deriv w)
        (- Equation.chartChristoffelContraction (I := I) g q (deriv w s) (deriv w s)
            (w s)) s := by
    filter_upwards [hsrc_ev, hgeo_ev, hcontAt_ev] with s hsrcs hgeos hcs
    exact Local.hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity_uniq (I := I) g q
      hcs hsrcs hgeos
  filter_upwards [hev_first, hev_second, hsrc_ev] with s hf hsd hsrcs
  refine ⟨?_, ?_⟩
  · have hpair : HasDerivAt (fun r => (w r, deriv w r))
        ((deriv w s,
          - Equation.chartChristoffelContraction (I := I) g q (deriv w s) (deriv w s)
              (w s))) s := hf.prodMk hsd
    have hrhs : uniqChartPhaseVF (I := I) g q (w s, deriv w s) =
        (deriv w s,
          - Equation.chartChristoffelContraction (I := I) g q (deriv w s) (deriv w s)
              (w s)) := by
      simp only [uniqChartPhaseVF_apply]
    rw [hrhs]; exact hpair
  · refine ⟨?_, Set.mem_univ _⟩
    have hp_ext_source : γ s ∈ (extChartAt I q).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrcs
    have hp_target : extChartAt I q (γ s) ∈ (extChartAt I q).target :=
      (extChartAt I q).map_source hp_ext_source
    have hws : w s = extChartAt I q (γ s) := by rw [hw_def, Connection.ParallelTransport.chartCurve_def]
    rw [hws]
    exact
      DifferentialGeometry.Geometry.Operator.extChartAt_target_subset_interior_of_boundaryless
      (I := I) q hp_target

private def uniqChartPhaseVFAuto (g : SmoothRiemannianMetric I M) (α : M) :
    ℝ → (E × E) → E × E :=
  fun t z =>
    let _ := t
    uniqChartPhaseVF (I := I) g α z

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] private lemma uniqChartPhaseVFAuto_apply
    (g : SmoothRiemannianMetric I M) (α : M) (t : ℝ) (z : E × E) :
    uniqChartPhaseVFAuto (I := I) g α t z = uniqChartPhaseVF (I := I) g α z := rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma uniqChartPhaseVF_lipschitzOnWith_locally
    (g : SmoothRiemannianMetric I M) (α : M)
    {z : E × E} (hz : z ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :
    ∃ K : ℝ≥0, ∃ s : Set (E × E), s ∈ 𝓝 z ∧
      LipschitzOnWith K (uniqChartPhaseVF (I := I) g α) s := by
  have hC1 : ContDiffOn ℝ 1 (uniqChartPhaseVF (I := I) g α)
      ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) := by
    have h := uniqChartPhaseVF_contDiffOn (I := I) g α
    exact h.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hopen : IsOpen ((interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :=
    isOpen_interior.prod isOpen_univ
  have hC1_at : ContDiffAt ℝ 1 (uniqChartPhaseVF (I := I) g α) z :=
    hC1.contDiffAt (hopen.mem_nhds hz)
  exact hC1_at.exists_lipschitzOnWith

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem uniqChartPhaseVF_orbit_uniqueness
    {g : SmoothRiemannianMetric I M} {α : M}
    {c₁ c₂ : ℝ → E × E} {z₀ : E × E}
    (hz₀ : z₀ ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
    (h1 : c₁ 0 = z₀) (h2 : c₂ 0 = z₀)
    (hd1 : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₁ (uniqChartPhaseVF (I := I) g α (c₁ t)) t ∧
        c₁ t ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
    (hd2 : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₂ (uniqChartPhaseVF (I := I) g α (c₂ t)) t ∧
        c₂ t ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) :
    c₁ =ᶠ[𝓝 (0 : ℝ)] c₂ := by
  classical
  obtain ⟨K, sNhd, hsNhd, hlip⟩ :=
    uniqChartPhaseVF_lipschitzOnWith_locally (I := I) g α hz₀
  set v : ℝ → (E × E) → E × E := uniqChartPhaseVFAuto (I := I) g α with hv_def
  set s : ℝ → Set (E × E) := fun _ => sNhd with hs_def
  have hv_lip : ∀ᶠ t in 𝓝 (0 : ℝ), LipschitzOnWith K (v t) (s t) :=
    Filter.Eventually.of_forall (fun _ => hlip)
  have hc1_in_s : ∀ᶠ t in 𝓝 (0 : ℝ), c₁ t ∈ sNhd := by
    have ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, (HasDerivAt c₁ (uniqChartPhaseVF (I := I) g α (c₁ t₀)) t₀ ∧
        c₁ t₀ ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E)) ∧
        ∀ᶠ t in 𝓝 t₀, HasDerivAt c₁ (uniqChartPhaseVF (I := I) g α (c₁ t)) t ∧
          c₁ t ∈ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E) := by
      refine ⟨0, ?_, hd1⟩
      exact hd1.self_of_nhds
    have hcont : ContinuousAt c₁ 0 := (hd1.self_of_nhds).1.continuousAt
    have hc1_z₀ : c₁ 0 ∈ sNhd := by rw [h1]; exact mem_of_mem_nhds hsNhd
    exact hcont.preimage_mem_nhds (by rw [h1]; exact hsNhd)
  have hc2_in_s : ∀ᶠ t in 𝓝 (0 : ℝ), c₂ t ∈ sNhd := by
    have hcont : ContinuousAt c₂ 0 := (hd2.self_of_nhds).1.continuousAt
    exact hcont.preimage_mem_nhds (by rw [h2]; exact hsNhd)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₁ (v t (c₁ t)) t ∧ c₁ t ∈ s t := by
    filter_upwards [hd1, hc1_in_s] with t htD htS
    exact ⟨htD.1, htS⟩
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt c₂ (v t (c₂ t)) t ∧ c₂ t ∈ s t := by
    filter_upwards [hd2, hc2_in_s] with t htD htS
    exact ⟨htD.1, htS⟩
  have heq : c₁ 0 = c₂ 0 := h1.trans h2.symm
  exact ODE_solution_unique_of_eventually (v := v) (s := s) (K := K) (t₀ := 0)
    hv_lip hf hg heq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem uniqChartPhaseVF_orbit_uniqueness_at
    {g : SmoothRiemannianMetric I M} {q : M}
    {c₁ c₂ : ℝ → E × E} {z₀ : E × E} {t : ℝ}
    (hz₀ : z₀ ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E))
    (h1 : c₁ t = z₀) (h2 : c₂ t = z₀)
    (hd1 : ∀ᶠ s in 𝓝 t,
      HasDerivAt c₁ (uniqChartPhaseVF (I := I) g q (c₁ s)) s ∧
        c₁ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E))
    (hd2 : ∀ᶠ s in 𝓝 t,
      HasDerivAt c₂ (uniqChartPhaseVF (I := I) g q (c₂ s)) s ∧
        c₂ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E)) :
    c₁ =ᶠ[𝓝 t] c₂ := by
  classical
  set d₁ : ℝ → E × E := fun s => c₁ (s + t) with hd₁_def
  set d₂ : ℝ → E × E := fun s => c₂ (s + t) with hd₂_def
  have hshift : Filter.Tendsto (fun s : ℝ => s + t) (𝓝 0) (𝓝 t) := by
    have h := (continuous_add_const t).tendsto (0 : ℝ)
    simpa using h
  have he1 : d₁ 0 = z₀ := by simp [hd₁_def, h1]
  have he2 : d₂ 0 = z₀ := by simp [hd₂_def, h2]
  have hdd1 : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt d₁ (uniqChartPhaseVF (I := I) g q (d₁ s)) s ∧
        d₁ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hshift.eventually hd1] with s hs
    obtain ⟨hder, hmem⟩ := hs
    refine ⟨?_, hmem⟩
    have hadd : HasDerivAt (fun r : ℝ => r + t) 1 s := by
      simpa using (hasDerivAt_id s).add_const t
    have hcomp := HasDerivAt.scomp s hder hadd
    change HasDerivAt (c₁ ∘ fun r : ℝ => r + t)
      (uniqChartPhaseVF (I := I) g q (c₁ (s + t))) s
    simpa [Function.comp_def, mul_one] using hcomp
  have hdd2 : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt d₂ (uniqChartPhaseVF (I := I) g q (d₂ s)) s ∧
        d₂ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hshift.eventually hd2] with s hs
    obtain ⟨hder, hmem⟩ := hs
    refine ⟨?_, hmem⟩
    have hadd : HasDerivAt (fun r : ℝ => r + t) 1 s := by
      simpa using (hasDerivAt_id s).add_const t
    have hcomp := HasDerivAt.scomp s hder hadd
    change HasDerivAt (c₂ ∘ fun r : ℝ => r + t)
      (uniqChartPhaseVF (I := I) g q (c₂ (s + t))) s
    simpa [Function.comp_def, mul_one] using hcomp
  have hdeq : d₁ =ᶠ[𝓝 (0 : ℝ)] d₂ :=
    uniqChartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := q) hz₀ he1 he2 hdd1 hdd2
  have hshift2 : Filter.Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
    have h := (continuous_add_const (-t)).tendsto t
    simpa [sub_eq_add_neg] using h
  filter_upwards [hshift2.eventually hdeq] with s hs
  simp only [hd₁_def, hd₂_def] at hs
  simpa using hs

omit [NeZero (Module.finrank ℝ E)] in
private theorem chartPhase_continuousAt_of_geodesicOn_uniq
    (g : SmoothRiemannianMetric I M) (q : M) {γ : ℝ → M} {O : Set ℝ} {t : ℝ}
    (hO_open : IsOpen O) (htO : t ∈ O)
    (hγ_cont : ContinuousOn γ O)
    (hsrc : ∀ s ∈ O, γ s ∈ (chartAt H q).source)
    (hgeo : ∀ s ∈ O, Equation.HasGeodesicEquationAt (I := I) g γ s) :
    ContinuousAt
      (fun r => (chartCurve (I := I) q γ r, deriv (chartCurve (I := I) q γ) r)) t := by
  have hev := chartPhase_eventually_of_geodesicOn_uniq (I := I) g q hO_open htO hγ_cont hsrc hgeo
  exact (hev.self_of_nhds.1).continuousAt

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] in
private theorem geodesic_eventuallyEq_of_chartPhase_eq_uniq
    (g : SmoothRiemannianMetric I M) (q : M) {γ₁ γ₂ : ℝ → M} {O : Set ℝ} {t : ℝ}
    (hO_open : IsOpen O) (htO : t ∈ O)
    (hγ₁_cont : ContinuousOn γ₁ O) (hγ₂_cont : ContinuousOn γ₂ O)
    (hsrc₁ : ∀ s ∈ O, γ₁ s ∈ (chartAt H q).source)
    (hsrc₂ : ∀ s ∈ O, γ₂ s ∈ (chartAt H q).source)
    (hgeo₁ : ∀ s ∈ O, Equation.HasGeodesicEquationAt (I := I) g γ₁ s)
    (hgeo₂ : ∀ s ∈ O, Equation.HasGeodesicEquationAt (I := I) g γ₂ s)
    (hphase :
      (chartCurve (I := I) q γ₁ t, deriv (chartCurve (I := I) q γ₁) t)
        = (chartCurve (I := I) q γ₂ t, deriv (chartCurve (I := I) q γ₂) t)) :
    γ₁ =ᶠ[𝓝 t] γ₂ := by
  classical
  set c₁ : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γ₁ s, deriv (chartCurve (I := I) q γ₁) s) with hc₁_def
  set c₂ : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γ₂ s, deriv (chartCurve (I := I) q γ₂) s) with hc₂_def
  have hd1 := chartPhase_eventually_of_geodesicOn_uniq (I := I) g q hO_open htO hγ₁_cont hsrc₁ hgeo₁
  have hd2 := chartPhase_eventually_of_geodesicOn_uniq (I := I) g q hO_open htO hγ₂_cont hsrc₂ hgeo₂
  set z₀ : E × E := c₁ t with hz₀_def
  have hz₀_mem : z₀ ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) :=
    (hd1.self_of_nhds).2
  have h1 : c₁ t = z₀ := rfl
  have h2 : c₂ t = z₀ := by rw [hz₀_def]; exact hphase.symm
  have hceq : c₁ =ᶠ[𝓝 t] c₂ :=
    uniqChartPhaseVF_orbit_uniqueness_at (I := I) (g := g) (q := q) hz₀_mem h1 h2 hd1 hd2
  have hsrc₁_ev : ∀ᶠ s in 𝓝 t, γ₁ s ∈ (chartAt H q).source := by
    filter_upwards [hO_open.mem_nhds htO] with s hs; exact hsrc₁ s hs
  have hsrc₂_ev : ∀ᶠ s in 𝓝 t, γ₂ s ∈ (chartAt H q).source := by
    filter_upwards [hO_open.mem_nhds htO] with s hs; exact hsrc₂ s hs
  filter_upwards [hceq, hsrc₁_ev, hsrc₂_ev] with s hs hs₁ hs₂
  have hfst : extChartAt I q (γ₁ s) = extChartAt I q (γ₂ s) := by
    have := congrArg Prod.fst hs
    simpa [hc₁_def, hc₂_def, Connection.ParallelTransport.chartCurve_def] using this
  have hγ₁_es : γ₁ s ∈ (extChartAt I q).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hs₁
  have hγ₂_es : γ₂ s ∈ (extChartAt I q).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hs₂
  exact (extChartAt I q).injOn hγ₁_es hγ₂_es hfst

end ChartPhaseODE

section GlobalUniqueness

variable [I.Boundaryless] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
theorem _root_.DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn.eqOn_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {f h : ℝ → M} {O : Set ℝ}
    (hO_open : IsOpen O) (hO_conn : IsPreconnected O)
    (hf : Equation.IsGeodesicOn (I := I) g f O) (hh : Equation.IsGeodesicOn (I := I) g h O)
    (hfc : ContinuousOn f O) (hhc : ContinuousOn h O)
    {q : ℝ} (hq : q ∈ O) (hgerm : f =ᶠ[𝓝 q] h) : EqOn f h O := by
  classical
  let S : Set (↥O) := {x | f =ᶠ[𝓝 (x : ℝ)] h}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases Filter.eventually_iff_exists_mem.mp hx with ⟨U, hU_nhds, hU_eq⟩
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
    have hmem : Subtype.val ⁻¹' V ∈ 𝓝 x :=
      (hV_open.preimage continuous_subtype_val).mem_nhds hxV
    refine Filter.mem_of_superset hmem ?_
    intro y hy
    exact Filter.eventually_iff_exists_mem.mpr
      ⟨V, hV_open.mem_nhds hy, fun r hr => hU_eq r (hVU hr)⟩
  have hP_closed : IsClosed {x : ↥O | f (x : ℝ) = h (x : ℝ)} := by
    have hf_sub : Continuous (fun x : ↥O => f (x : ℝ)) :=
      hfc.comp_continuous continuous_subtype_val (fun x => x.2)
    have hh_sub : Continuous (fun x : ↥O => h (x : ℝ)) :=
      hhc.comp_continuous continuous_subtype_val (fun x => x.2)
    exact isClosed_eq hf_sub hh_sub
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_clusterPt]
    intro x hx
    have hx_closure : x ∈ closure S := mem_closure_iff_clusterPt.mpr hx
    have hS_sub_P : S ⊆ {y : ↥O | f (y : ℝ) = h (y : ℝ)} := by
      intro y hy
      exact hy.self_of_nhds
    have hfeet : f (x : ℝ) = h (x : ℝ) :=
      hP_closed.closure_subset (closure_mono hS_sub_P hx_closure)
    set p : M := f (x : ℝ) with hp_def
    have hp_source : p ∈ (chartAt H p).source := mem_chart_source H p
    have hf_contAt : ContinuousAt f (x : ℝ) :=
      (hfc (x : ℝ) x.2).continuousAt (hO_open.mem_nhds x.2)
    have hh_contAt : ContinuousAt h (x : ℝ) :=
      (hhc (x : ℝ) x.2).continuousAt (hO_open.mem_nhds x.2)
    have hsrcf_nhds : f ⁻¹' (chartAt H p).source ∈ 𝓝 (x : ℝ) :=
      hf_contAt (by rw [hp_def]; exact (chartAt H p).open_source.mem_nhds hp_source)
    have hsrh_nhds : h ⁻¹' (chartAt H p).source ∈ 𝓝 (x : ℝ) :=
      hh_contAt ((chartAt H p).open_source.mem_nhds (by
        rw [← hfeet]
        exact hp_source))
    have hnbhd : O ∩ (f ⁻¹' (chartAt H p).source ∩
        h ⁻¹' (chartAt H p).source) ∈ 𝓝 (x : ℝ) :=
      Filter.inter_mem (hO_open.mem_nhds x.2) (Filter.inter_mem hsrcf_nhds hsrh_nhds)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hnbhd
    have hU_sub_O : U ⊆ O := fun y hy => (hU_sub hy).1
    have hsrcf : ∀ y ∈ U, f y ∈ (chartAt H p).source :=
      fun y hy => (hU_sub hy).2.1
    have hsrh : ∀ y ∈ U, h y ∈ (chartAt H p).source :=
      fun y hy => (hU_sub hy).2.2
    have hphase_f : ContinuousAt
        (fun r => (chartCurve (I := I) p f r,
          deriv (chartCurve (I := I) p f) r)) (x : ℝ) :=
      chartPhase_continuousAt_of_geodesicOn_uniq g p hU_open hxU
        (hfc.mono hU_sub_O) hsrcf (fun y hy => hf y (hU_sub_O hy))
    have hphase_h : ContinuousAt
        (fun r => (chartCurve (I := I) p h r,
          deriv (chartCurve (I := I) p h) r)) (x : ℝ) :=
      chartPhase_continuousAt_of_geodesicOn_uniq g p hU_open hxU
        (hhc.mono hU_sub_O) hsrh (fun y hy => hh y (hU_sub_O hy))
    set cf : ↥O → E × E := fun y =>
      (chartCurve (I := I) p f (y : ℝ), deriv (chartCurve (I := I) p f) (y : ℝ))
      with hcf_def
    set ch : ↥O → E × E := fun y =>
      (chartCurve (I := I) p h (y : ℝ), deriv (chartCurve (I := I) p h) (y : ℝ))
      with hch_def
    have hcf_cont : ContinuousAt cf x := by
      rw [hcf_def]
      exact hphase_f.comp continuousAt_subtype_val
    have hch_cont : ContinuousAt ch x := by
      rw [hch_def]
      exact hphase_h.comp continuousAt_subtype_val
    have hc_eq : ∀ y ∈ S, cf y = ch y := by
      intro y hy
      have hcc : chartCurve (I := I) p f =ᶠ[𝓝 (y : ℝ)]
          chartCurve (I := I) p h := by
        filter_upwards [hy] with r hr
        simp only [Connection.ParallelTransport.chartCurve_def, hr]
      have hfst : chartCurve (I := I) p f (y : ℝ) =
          chartCurve (I := I) p h (y : ℝ) := hcc.self_of_nhds
      have hsnd : deriv (chartCurve (I := I) p f) (y : ℝ) =
          deriv (chartCurve (I := I) p h) (y : ℝ) :=
        Filter.EventuallyEq.deriv_eq hcc
      simp only [hcf_def, hch_def, hfst, hsnd]
    let l : Filter (↥O) := 𝓝 x ⊓ 𝓟 S
    let : NeBot l := hx
    have hS_mem : S ∈ l := by
      rw [show l = 𝓝 x ⊓ 𝓟 S by rfl]
      exact Filter.mem_inf_of_right (by simp)
    have hc_event : cf =ᶠ[l] ch := by
      filter_upwards [hS_mem] with y hy
      exact hc_eq y hy
    have hc_at : cf x = ch x :=
      tendsto_nhds_unique_of_eventuallyEq
        (hcf_cont.mono_left inf_le_left) (hch_cont.mono_left inf_le_left) hc_event
    have hphase :
        (chartCurve (I := I) p f (x : ℝ), deriv (chartCurve (I := I) p f) (x : ℝ)) =
          (chartCurve (I := I) p h (x : ℝ), deriv (chartCurve (I := I) p h) (x : ℝ)) := by
      simpa [hcf_def, hch_def] using hc_at
    exact geodesic_eventuallyEq_of_chartPhase_eq_uniq g p hU_open hxU
      (hfc.mono hU_sub_O) (hhc.mono hU_sub_O) hsrcf hsrh
      (fun y hy => hf y (hU_sub_O hy)) (fun y hy => hh y (hU_sub_O hy)) hphase
  have hqS : (⟨q, hq⟩ : ↥O) ∈ S := by
    set p : M := f q with hp_def
    have hp_source : p ∈ (chartAt H p).source := mem_chart_source H p
    have hf_contAt : ContinuousAt f q :=
      (hfc q hq).continuousAt (hO_open.mem_nhds hq)
    have hh_contAt : ContinuousAt h q :=
      (hhc q hq).continuousAt (hO_open.mem_nhds hq)
    have hsrcf_nhds : f ⁻¹' (chartAt H p).source ∈ 𝓝 q :=
      hf_contAt (by rw [hp_def]; exact (chartAt H p).open_source.mem_nhds hp_source)
    have hsrh_nhds : h ⁻¹' (chartAt H p).source ∈ 𝓝 q :=
      hh_contAt ((chartAt H p).open_source.mem_nhds (by
        rw [show h q = f q by rw [hgerm.self_of_nhds]]
        exact hp_source))
    have hnbhd : O ∩ (f ⁻¹' (chartAt H p).source ∩
        h ⁻¹' (chartAt H p).source) ∈ 𝓝 q :=
      Filter.inter_mem (hO_open.mem_nhds hq) (Filter.inter_mem hsrcf_nhds hsrh_nhds)
    obtain ⟨U, hU_sub, hU_open, hqU⟩ := mem_nhds_iff.mp hnbhd
    have hU_sub_O : U ⊆ O := fun y hy => (hU_sub hy).1
    have hsrcf : ∀ y ∈ U, f y ∈ (chartAt H p).source :=
      fun y hy => (hU_sub hy).2.1
    have hsrh : ∀ y ∈ U, h y ∈ (chartAt H p).source :=
      fun y hy => (hU_sub hy).2.2
    have hphase :
        (chartCurve (I := I) p f q, deriv (chartCurve (I := I) p f) q) =
          (chartCurve (I := I) p h q, deriv (chartCurve (I := I) p h) q) := by
      have hcc : chartCurve (I := I) p f =ᶠ[𝓝 q] chartCurve (I := I) p h := by
        filter_upwards [hgerm] with r hr
        rw [Connection.ParallelTransport.chartCurve_def, Connection.ParallelTransport.chartCurve_def, hr]
      have hfst : chartCurve (I := I) p f q = chartCurve (I := I) p h q :=
        hcc.self_of_nhds
      have hsnd : deriv (chartCurve (I := I) p f) q =
          deriv (chartCurve (I := I) p h) q := Filter.EventuallyEq.deriv_eq hcc
      rw [hfst, hsnd]
    exact geodesic_eventuallyEq_of_chartPhase_eq_uniq g p hU_open hqU
      (hfc.mono hU_sub_O) (hhc.mono hU_sub_O) hsrcf hsrh
      (fun y hy => hf y (hU_sub_O hy)) (fun y hy => hh y (hU_sub_O hy)) hphase
  have : PreconnectedSpace (↥O) := isPreconnected_iff_preconnectedSpace.mp hO_conn
  have hS_univ : S = Set.univ :=
    (show IsClopen S from ⟨hS_closed, hS_open⟩).eq_univ ⟨⟨q, hq⟩, hqS⟩
  intro t ht
  have htS : (⟨t, ht⟩ : ↥O) ∈ S := by rw [hS_univ]; exact Set.mem_univ _
  exact htS.self_of_nhds

end GlobalUniqueness

end Local


end DifferentialGeometry.Geometry.Geodesic

end
