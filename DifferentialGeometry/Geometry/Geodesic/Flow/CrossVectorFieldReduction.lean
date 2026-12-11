module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Geometry.Geodesic.Equation.FromIntegralCurve
public import DifferentialGeometry.Analysis.ODE.Gluing

public section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Geodesic


namespace Flow


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem gc_vf_chart_coincidence
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α α' : M)
    {f : ℝ → TangentBundle I M} {t₀ : ℝ}
    (hα : (f t₀).proj ∈ (chartAt H α).source)
    (hα' : (f t₀).proj ∈ (chartAt H α').source)
    (hf : IsMIntegralCurveAt f (Equation.geodesicVectorFieldChart (I := I) g α) t₀) :
    IsMIntegralCurveAt f (Equation.geodesicVectorFieldChart (I := I) g α') t₀ := by
  classical
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hf_contAt : ContinuousAt f t₀ := hf.continuousAt
  have hproj_contAt : ContinuousAt (fun t => (f t).proj) t₀ :=
    hπ_cont.continuousAt.comp hf_contAt
  have hα_nhds : (fun t => (f t).proj) ⁻¹' (chartAt H α).source ∈ 𝓝 t₀ :=
    hproj_contAt.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds hα)
  have hα'_nhds : (fun t => (f t).proj) ⁻¹' (chartAt H α').source ∈ 𝓝 t₀ :=
    hproj_contAt.preimage_mem_nhds ((chartAt H α').open_source.mem_nhds hα')
  unfold IsMIntegralCurveAt at hf ⊢
  filter_upwards [hf, hα_nhds, hα'_nhds] with t htD ht_α ht_α'
  have ht_α2 : (f t).proj ∈ (chartAt H α).source := ht_α
  have ht_α'2 : (f t).proj ∈ (chartAt H α').source := ht_α'
  have hvf_eq : Equation.geodesicVectorFieldChart (I := I) g α (f t) =
      Equation.geodesicVectorFieldChart (I := I) g α' (f t) :=
    geodesicVectorFieldChart_eq_of_proj_mem (I := I) g α α' (p := f t) ht_α2 ht_α'2
  exact hvf_eq ▸ htD

omit [NeZero (Module.finrank ℝ E)] in
theorem gc_cross_vf_projection_uniqueness
    [I.Boundaryless] [CompleteSpace E]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t₀ : ℝ}
    (hγ : Equation.IsGeodesicAt (I := I) g γ t₀) :
    ∃ f₁ : ℝ → TangentBundle I M,
      (f₁ t₀).proj = γ t₀ ∧
      IsMIntegralCurveAt f₁ (Equation.geodesicVectorFieldChart (I := I) g (γ t₀)) t₀ ∧
      γ =ᶠ[𝓝 t₀] (fun t => (f₁ t).proj) := by
  classical
  obtain ⟨α, f, hproj, hα_source, hf⟩ := hγ
  have hft₀ : (f t₀).proj = γ t₀ := hproj t₀
  have hγt₀_source : (f t₀).proj ∈ (chartAt H (γ t₀)).source := by
    rw [hft₀]; exact mem_chart_source H (γ t₀)
  obtain ⟨f₁, hf₁_initial, hf₁⟩ :=
    Equation.exists_chartCenteredLift_at (I := I) g (γ t₀) ((f t₀).snd : E) t₀
  have hf₁_proj : (f₁ t₀).proj = γ t₀ := by rw [hf₁_initial]
  refine ⟨f₁, hf₁_proj, hf₁, ?_⟩
  have hf_at_γ : IsMIntegralCurveAt f
      (Equation.geodesicVectorFieldChart (I := I) g (γ t₀)) t₀ :=
    gc_vf_chart_coincidence (I := I) g α (γ t₀) hα_source hγt₀_source hf
  have h0 : f₁ t₀ = f t₀ := by
    rw [hf₁_initial]
    rw [← hft₀]
  have hfe : f₁ =ᶠ[𝓝 t₀] f := by
    have hsrc₁ : (f₁ t₀).proj ∈ (chartAt H (γ t₀)).source := by
      rw [hf₁_proj]; exact mem_chart_source H (γ t₀)
    exact Local.isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
      (I := I) (g := g) (α := γ t₀) (t₀ := t₀)
      (f₁ := f₁) (f₂ := f) hsrc₁ hf₁ hf_at_γ h0
  filter_upwards [hfe] with t ht
  rw [ht, hproj t]

omit [NeZero (Module.finrank ℝ E)] in
theorem _root_.DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicAt.hasGeodesicEquationAt
    [I.Boundaryless] [CompleteSpace E]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {t₀ : ℝ}
    (hγ : Equation.IsGeodesicAt (I := I) g γ t₀) :
    Equation.HasGeodesicEquationAt (I := I) g γ t₀ := by
  obtain ⟨f₁, hf₁_proj_t₀, hf₁, hcross⟩ :=
    gc_cross_vf_projection_uniqueness (I := I) (g := g) (γ := γ) (t₀ := t₀) hγ
  exact Equation.IsGeodesicAt.hasGeodesicEquationAt_of_chartCentered_lift_eventuallyEq
    (I := I) (g := g) (γ := γ) (t₀ := t₀) (f₁ := f₁) hf₁ hf₁_proj_t₀ hcross

section MovingFootToFixedChart

variable [I.Boundaryless]

end MovingFootToFixedChart

omit [NeZero (Module.finrank ℝ E)] in
private lemma hasGeodesicEquationAt_comp_sub_const
    {g : SmoothRiemannianMetric I M} {η : ℝ → M} {T t : ℝ}
    (h : Equation.HasGeodesicEquationAt (I := I) g η (t - T)) :
    Equation.HasGeodesicEquationAt (I := I) g (fun s => η (s - T)) t := by
  obtain ⟨hcont, v, a, hv, hev, ha, hgeo⟩ := h
  have hshift : Equation.chartLocalCurve (I := I) (fun s => η (s - T)) t =
      fun s => Equation.chartLocalCurve (I := I) η (t - T) (s - T) := by funext s; rfl
  refine ⟨ContinuousAt.comp (f := fun s => s - T) hcont
    (continuous_sub_right T).continuousAt, v, a, ?_, ?_, ?_, ?_⟩
  · rw [hshift]; exact hv.comp_sub_const t T
  · rw [hshift]
    have hderiv : ∀ s,
        deriv (fun s => Equation.chartLocalCurve (I := I) η (t - T) (s - T)) s =
          deriv (Equation.chartLocalCurve (I := I) η (t - T)) (s - T) := fun s =>
      deriv_comp_sub_const (Equation.chartLocalCurve (I := I) η (t - T)) T s
    have hev' : ∀ᶠ s in nhds t, HasDerivAt
        (Equation.chartLocalCurve (I := I) η (t - T))
        (deriv (Equation.chartLocalCurve (I := I) η (t - T)) (s - T)) (s - T) :=
      ((continuous_sub_right T).continuousAt).eventually hev
    filter_upwards [hev'] with s hs
    rw [hderiv s]; exact hs.comp_sub_const s T
  · rw [hshift]
    have hd2 : (fun s => deriv
        (fun s => Equation.chartLocalCurve (I := I) η (t - T) (s - T)) s) =
        fun s => deriv (Equation.chartLocalCurve (I := I) η (t - T)) (s - T) := by
      funext s; exact deriv_comp_sub_const (Equation.chartLocalCurve (I := I) η (t - T)) T s
    rw [hd2]; exact ha.comp_sub_const t T
  · exact hgeo

omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_glue_at_limit
    (g : SmoothRiemannianMetric I M)
    {γ η : ℝ → M} {T δ : ℝ} (hδ : 0 < δ)
    (hγ : Equation.IsGeodesicOn (I := I) g γ (Set.Iio T))
    (hη : Equation.IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ))
    (hmatch : γ =ᶠ[nhdsWithin T (Set.Iio T)] (fun t => η (t - T))) :
    Equation.IsGeodesicOn (I := I) g (fun t => if t < T then γ t else η (t - T))
      (Set.Iio (T + δ)) := by
  refine DifferentialGeometry.Analysis.ODE.glue_at_point_of_eventuallyEq
    (P := fun G t => Equation.HasGeodesicEquationAt (I := I) g G t) ?_ hδ ?_ hγ hη hmatch
  · intro γ γ' t hval heq h
    exact Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at hval heq h
  · intro η T t h
    exact hasGeodesicEquationAt_comp_sub_const h

omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_glue_at_limit_Ioo
    (g : SmoothRiemannianMetric I M)
    {γ η : ℝ → M} {a T δ : ℝ} (hδ : 0 < δ) (haT : a < T)
    (hγ : Equation.IsGeodesicOn (I := I) g γ (Set.Ioo a T))
    (hη : Equation.IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ))
    (hmatch : γ =ᶠ[nhdsWithin T (Set.Iio T)] (fun t => η (t - T))) :
    Equation.IsGeodesicOn (I := I) g (fun t => if t < T then γ t else η (t - T))
      (Set.Ioo a (T + δ)) := by
  refine DifferentialGeometry.Analysis.ODE.glue_at_point_of_eventuallyEq_Ioo
    (P := fun G t => Equation.HasGeodesicEquationAt (I := I) g G t) ?_ hδ haT ?_ hγ hη hmatch
  · intro γ γ' t hval heq h
    exact Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at hval heq h
  · intro η T t h
    exact hasGeodesicEquationAt_comp_sub_const h

end Flow


end DifferentialGeometry.Geometry.Geodesic

end
