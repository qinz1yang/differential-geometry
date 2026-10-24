import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.TangentLift
import DifferentialGeometry.Geometry.Geodesic.Local.Uniqueness
import DifferentialGeometry.Geometry.Geodesic.Maximal.Uniqueness
import DifferentialGeometry.Geometry.Manifold.IntegralCurve.Connected

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology NNReal Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.Measure

section MaximalGeodesicWitnessFromLift

variable [I.Boundaryless] [CompleteSpace E]

omit [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
theorem exists_interval_isGeodesicOnWithInitial_of_integralCurveAt
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {g_v : ℝ → TangentBundle I M}
    (hg0 : g_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hg_int : IsMIntegralCurveAt g_v
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∃ (ε : ℝ), 0 < ε ∧
      IsMIntegralCurveOn g_v (geodesicVectorFieldChart (I := I) g p)
        (Metric.ball (0 : ℝ) ε) ∧
      IsGeodesicOnWithInitial (I := I) g
        (projectCurve (I := I) g_v) (Metric.ball (0 : ℝ) ε) p v ∧
      (∀ s ∈ Metric.ball (0 : ℝ) ε, (g_v s).proj ∈ (chartAt H p).source) := by
  classical
  have hg_int' := hg_int
  rw [isMIntegralCurveAt_iff'] at hg_int'
  obtain ⟨ε₀, hε₀, hg_on⟩ := hg_int'
  have hcont_g_v : ContinuousAt g_v 0 := hg_int.continuousAt
  have hπ_cont : Continuous
      (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
    FiberBundle.continuous_proj E (TangentSpace I)
  have hcomp : ContinuousAt (fun s => (g_v s).proj) 0 :=
    hπ_cont.continuousAt.comp hcont_g_v
  have hp_open : IsOpen (chartAt H p).source := (chartAt H p).open_source
  have hp_mem : p ∈ (chartAt H p).source := mem_chart_source H p
  have hg0_proj : (g_v 0).proj = p := by rw [hg0]
  have hpreim_nhds :
      (fun s => (g_v s).proj) ⁻¹' (chartAt H p).source ∈ 𝓝 (0 : ℝ) := by
    apply hcomp.preimage_mem_nhds
    rw [hg0_proj]; exact hp_open.mem_nhds hp_mem
  obtain ⟨ε₁, hε₁, hε₁_sub⟩ := Metric.mem_nhds_iff.mp hpreim_nhds
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ?_, ?_, ?_⟩
  · exact hg_on.mono (_root_.Metric.ball_subset_ball (min_le_left _ _))
  · refine ⟨g_v, fun _ => rfl, hg0, ?_⟩
    apply (isMIntegralCurveOn_geodesicVectorFieldChart_iff g p
      (fun s hs => hε₁_sub (_root_.Metric.ball_subset_ball (min_le_right _ _) hs))).mp
    exact hg_on.mono (_root_.Metric.ball_subset_ball (min_le_left _ _))
  · intro s hs
    have hs_ε₁ : s ∈ Metric.ball (0 : ℝ) ε₁ :=
      _root_.Metric.ball_subset_ball (min_le_right _ _) hs
    exact hε₁_sub hs_ε₁

end MaximalGeodesicWitnessFromLift

section ClopenPropagation

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isMIntegralCurveOn_eq_of_isPreconnected
    (g : SmoothRiemannianMetric I M) (p : M)
    {f₁ f₂ : ℝ → TangentBundle I M}
    {K : Set ℝ} (hK_open : IsOpen K) (hK_conn : IsPreconnected K)
    (h0_K : (0 : ℝ) ∈ K)
    (hf₁_on : IsMIntegralCurveOn f₁ (geodesicVectorFieldChart (I := I) g p) K)
    (hf₂_on : IsMIntegralCurveOn f₂ (geodesicVectorFieldChart (I := I) g p) K)
    (hf₁_source : ∀ s ∈ K, (f₁ s).proj ∈ (chartAt H p).source)
    (h0_eq : f₁ 0 = f₂ 0) :
    Set.EqOn f₁ f₂ K :=
  DifferentialGeometry.Geometry.Manifold.isMIntegralCurveOn_eqOn_of_isPreconnected
    (I := I.tangent) (M := TangentBundle I M)
    (v := geodesicVectorFieldChart (I := I) g p)
    hK_open hK_conn h0_K
    (fun t ht => (geodesicVectorFieldChart_contMDiffAt (I := I) g p
      (hf₁_source t ht)).of_le (by simp))
    hf₁_on hf₂_on h0_eq

end ClopenPropagation

section PicardLiftProjEqMaximalGeodesic

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem picardLift_proj_eq_maximalGeodesic_on_ball
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {g_v : ℝ → TangentBundle I M}
    (hg0 : g_v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hg_int : IsMIntegralCurveAt g_v
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∃ (ε : ℝ), 0 < ε ∧
      ∀ t ∈ Metric.ball (0 : ℝ) ε,
        maximalGeodesic (I := I) g p v t = (g_v t).proj := by
  classical
  obtain ⟨ε, hε, _, hgeo, _⟩ :=
    exists_interval_isGeodesicOnWithInitial_of_integralCurveAt (I := I) (g := g) (p := p)
      (v := v) hg0 hg_int
  refine ⟨ε, hε, ?_⟩
  exact maximalGeodesic_eqOn g Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected
    (Metric.mem_ball_self hε) hgeo

end PicardLiftProjEqMaximalGeodesic

section ChartFlowOrbitLiftProjEqMaximalGeodesic

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartFlowOrbitLift_proj_eq_maximalGeodesic_eventually
    (g : SmoothRiemannianMetric I M) (p : M) (v : E)
    {Φ : (E × E) × ℝ → E × E}
    (hF_0 : chartFlowOrbitLift (I := I) Φ p v 0 = (⟨p, v⟩ : TangentBundle I M))
    (hF_int : IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
      (geodesicVectorFieldChart (I := I) g p) 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      (chartFlowOrbitLift (I := I) Φ p v s).proj =
        maximalGeodesic (I := I) g p v s := by
  classical
  obtain ⟨g_v, hg0, hg_int⟩ :=
    exists_isMIntegralCurveAt_geodesicVectorFieldChart (I := I) (g := g)
      (p := p) (v := v)
  obtain ⟨ε, hε, h_max_eq⟩ :=
    picardLift_proj_eq_maximalGeodesic_on_ball (I := I) (g := g) (p := p)
      (v := v) hg0 hg_int
  have hF_proj_0 : (chartFlowOrbitLift (I := I) Φ p v 0).proj = p := by
    rw [hF_0]
  have hp_source : (g_v 0).proj ∈ (chartAt H p).source := by
    rw [hg0]; exact mem_chart_source H p
  have h0_eq : g_v 0 = chartFlowOrbitLift (I := I) Φ p v 0 := by
    rw [hg0, hF_0]
  have hgF_ev :=
    isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
      (I := I) (g := g) (α := p) (t₀ := 0)
      (f₁ := g_v) (f₂ := chartFlowOrbitLift (I := I) Φ p v)
      hp_source hg_int hF_int h0_eq
  have h_ball_nhds : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
  filter_upwards [hgF_ev, h_ball_nhds] with s hs_eq hs_ball
  have h_max_s : maximalGeodesic (I := I) g p v s = (g_v s).proj :=
    h_max_eq s hs_ball
  rw [h_max_s, ← hs_eq]

end ChartFlowOrbitLiftProjEqMaximalGeodesic

section HeadlineRD2

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_chartFlowOrbitLift_eventually_proj_eq_maximalGeodesic
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ (ρ T : ℝ) (Φ : (E × E) × ℝ → E × E),
      0 < ρ ∧ 0 < T ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        Φ (((extChartAt I p p, v) : E × E), 0) =
          ((extChartAt I p p, v) : E × E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Icc (-T) T,
        Φ (((extChartAt I p p, v) : E × E), s) ∈
          (interior (extChartAt I p).target) ×ˢ (Set.univ : Set E)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ, ∀ s ∈ Set.Ioo (-T) T,
        HasDerivAt (fun s' : ℝ => Φ (((extChartAt I p p, v) : E × E), s'))
          (chartPhaseVF (I := I) g p
            (Φ (((extChartAt I p p, v) : E × E), s))) s) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        chartFlowOrbitLift (I := I) Φ p v 0 =
          (⟨p, v⟩ : TangentBundle I M)) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        IsMIntegralCurveAt (chartFlowOrbitLift (I := I) Φ p v)
          (geodesicVectorFieldChart (I := I) g p) 0) ∧
      (∀ v ∈ Metric.ball (0 : E) ρ,
        ∀ᶠ s in 𝓝 (0 : ℝ),
          (chartFlowOrbitLift (I := I) Φ p v s).proj =
            maximalGeodesic (I := I) g p v s) := by
  classical
  obtain ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, hF_0,
    _hF_proj, _hF_chartPush, hF_int⟩ :=
    exists_uniform_chartFlowOrbitLift (I := I) (g := g) (p := p)
  refine ⟨ρ, T, Φ, hρ_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, hF_0,
    hF_int, ?_⟩
  intro v hv
  exact chartFlowOrbitLift_proj_eq_maximalGeodesic_eventually
    (I := I) (g := g) (p := p) (v := v) (Φ := Φ) (hF_0 v hv) (hF_int v hv)

end HeadlineRD2

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

end
