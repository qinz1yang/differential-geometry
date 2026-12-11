module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentProtection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmoothFirstExit

public section
section x_descaf_design_110_22

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_seed_to_ball_path (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    {p y x : P.Carrier} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ riemannianBallOf g p r) (hx : x ∈ riemannianBallOf g p (2 * r)) :
    ∃ γ : ℝ → P.Carrier, γ 0 = y ∧ γ 1 = x ∧
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ (Icc (0 : ℝ) 1) ∧
      metricPathELength g γ 0 1 < ENNReal.ofReal (3 * r) := by
  have hd : riemannianEDistOf g y x < ENNReal.ofReal (3 * r) := by
    have hy' : riemannianEDistOf g y p < ENNReal.ofReal r := by
      rw [riemannianEDistOf_comm]
      exact hy
    have hsum := (riemannianEDistOf_triangle g y p x).trans_lt (ENNReal.add_lt_add hy' hx)
    have heq : ENNReal.ofReal r + ENNReal.ofReal (2 * r) = ENNReal.ofReal (3 * r) := by
      rw [← ENNReal.ofReal_add hr.le (by positivity)]
      congr 1
      ring
    exact hsum.trans_eq heq
  exact exists_lt_of_edistOf_lt g hd

theorem seed_trace_point_unique (H : EventData.ObservedHistory.{u})
    {a v t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t} (hav : a ≤ v) (hvt : v ≤ t)
    {y : (H.stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) y)
    (B : BackwardPointTrace H (H.activeStage v) (H.activeStage t) (H.activeStage_mono hvt) y) :
    A.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt) =
      B.point (H.activeStage v) le_rfl (H.activeStage_mono hvt) := by
  have heq : A.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvt) = B :=
    Subsingleton.elim _ _
  exact congrArg (fun C => C.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) heq

theorem enlarged_rm_bound_along_seed_trace
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {a c₁ : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁) :
    ∃ T₀ ρ₀ K₀ : ℝ, 0 < T₀ ∧ 0 < ρ₀ ∧ 0 < K₀ ∧
      ∀ (s : RegularSlice F.observation) (l : Icc (0 : ℝ) s.history.horizon)
        (hlt : l ≤ sliceTop s) (y : (s.history.stageAt (sliceTop s)).Carrier)
        (r : ℝ), 0 < r →
      (∀ v : Icc (0 : ℝ) s.history.horizon, l ≤ v →
        T₀ ≤ (v : ℝ) ∧ r ≤ ρ₀ * Real.sqrt v) →
      (∀ (v : Icc (0 : ℝ) s.history.horizon) (_ : l ≤ v),
        ∃ yv : (s.history.stageAt v).Carrier,
          hasSmallParabolicCurvature s.history v yv (a * r) ∧
          ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage v) v) yv (a * r) ∧
          ∃ A : BackwardPointTrace s.history (s.history.activeStage v)
              (s.history.activeStage (sliceTop s))
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) y,
            A.point (s.history.activeStage v) le_rfl
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) = yv) →
      ∃ A : BackwardPointTrace s.history (s.history.activeStage l)
          (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hlt) y,
        ∀ (v : Icc (0 : ℝ) s.history.horizon) (hlv : l ≤ v),
          ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
            (A.point (s.history.activeStage v) (s.history.activeStage_mono hlv)
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2))) (20 * r),
            Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
              (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K₀ / r ^ 2 := by
  obtain ⟨T₀, ρ₀, K₀, hT, hρ, hK, henlarge⟩ := enlarged_rm_bound_of_slice_seed Hp ha hc₁
  refine ⟨T₀, ρ₀, K₀, hT, hρ, hK, ?_⟩
  intro s l hlt y r hr hsize hseed
  obtain ⟨_, _, _, A, _⟩ := hseed l le_rfl
  refine ⟨A, ?_⟩
  intro v hlv q hq
  obtain ⟨yv, hseedv, hvolv, B, hB⟩ := hseed v hlv
  have hpoint := (seed_trace_point_unique s.history (hat := hlt) hlv
    (show v ≤ sliceTop s from v.property.2) A B).trans hB
  have hq' : q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v) yv (20 * r) := by
    rwa [hpoint] at hq
  exact henlarge s v yv r hr (hsize v hlv).1 (hsize v hlv).2 hseedv hvolv q hq'

theorem smooth_path_first_exit_scaled (P : ThreeManifold.EventData.OrientedThreeStage.{u}) {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (hS : IsSolutionOn S D)
    {a b K τ r : ℝ} (hab : a ≤ b) (hK : 0 ≤ K) (hr : 0 < r)
    (hcarrier : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (htime : b - a ≤ τ * r ^ 2) (hτ : Real.exp (9 * K * τ) < 2)
    (γ : ℝ → P.Carrier) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ (Icc (0 : ℝ) 1))
    (hlen : metricPathELength (S.metric b) γ 0 1 ≤ ENNReal.ofReal (3 * r))
    (hRm : ∀ t ∈ Icc a b, ∀ x ∈ riemannianBallOf (S.metric t) (γ 0) (20 * r),
      Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤ K / r ^ 2) :
    ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1,
      γ s ∈ riemannianBallOf (S.metric t) (γ 0) (20 * r) ∧
      Real.sqrt (normSq0S (S.metric t) (γ s) 4 (S.rm04 t (γ s))) ≤ K / r ^ 2 := by
  have hroom : Real.exp (9 * (K / r ^ 2) * (b - a)) * (3 * r) < 20 * r := by
    have he : 9 * (K / r ^ 2) * (b - a) ≤ 9 * K * τ := by
      have heq : 9 * (K / r ^ 2) * (τ * r ^ 2) = 9 * K * τ := by
        field_simp
      exact (mul_le_mul_of_nonneg_left htime
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (div_nonneg hK (sq_nonneg r)))).trans_eq heq
    have hlt := (Real.exp_le_exp.mpr he).trans_lt hτ
    have hprod := mul_lt_mul_of_pos_right hlt (mul_pos (by norm_num : (0 : ℝ) < 3) hr)
    calc
      Real.exp (9 * (K / r ^ 2) * (b - a)) * (3 * r) < 2 * (3 * r) := hprod
      _ = 6 * r := by ring
      _ < 20 * r := by linarith only [hr]
  have hstay := smooth_path_first_exit P S hS hab (by positivity : 0 ≤ K / r ^ 2)
    (by positivity : 0 ≤ 3 * r) hcarrier hregular γ hγ hlen hroom hRm
  intro t ht s hs
  exact ⟨hstay t ht s hs, hRm t ht (γ s) (hstay t ht s hs)⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end x_descaf_design_110_22

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
   DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_global_seed_path (P : ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    {p y x : P.Carrier} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ riemannianBallOf g p r) (hx : x ∈ riemannianBallOf g p (2 * r)) :
    ∃ γ : ℝ → P.Carrier, γ 0 = y ∧ γ 1 = x ∧
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ ∧
      (∀ s, γ s = γ (projIcc (0 : ℝ) 1 zero_le_one s)) ∧
      metricPathELength g γ 0 1 < ENNReal.ofReal (3 * r) := by
  obtain ⟨β, hβ0, hβ1, hβ, hlen⟩ := exists_seed_to_ball_path P g hr hy hx
  let γ := β ∘ Real.smoothTransition
  have hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ := by
    rw [← contMDiffOn_univ]
    apply hβ.comp
    · rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      fun_prop
    · intro s _
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨γ, by simpa [γ] using hβ0, by simpa [γ] using hβ1, hγ, ?_, ?_⟩
  · intro s
    simp only [γ, Function.comp_apply, Real.smoothTransition.projIcc]
  · have heq : metricPathELength g γ 0 1 = metricPathELength g β 0 1 := by
      let : RiemannianBundle (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel : P.Carrier → Type _) := ⟨g.toRiemannianMetric⟩
      change pathELength DifferentialGeometry.Topology.Manifold.Background.ThreeModel (β ∘ Real.smoothTransition) 0 1 = pathELength DifferentialGeometry.Topology.Manifold.Background.ThreeModel β 0 1
      rw [pathELength_comp_of_monotoneOn zero_le_one (Real.smoothTransition.monotone.monotoneOn _)]
      · simp only [Real.smoothTransition.zero, Real.smoothTransition.one]
      · exact (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).contDiffOn.differentiableOn (by norm_num)
      · simpa only [Real.smoothTransition.zero, Real.smoothTransition.one] using
          hβ.mdifferentiableOn (by norm_num)
    exact heq.trans_lt hlen

theorem lift_global_outgoing_path
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p) {r Λ K : ℝ}
    (hr : 0 < r) (hΛ : 1 ≤ Λ) (hKΛ : 2 * (9 * K) < Λ ^ 2)
    (hδ : ∀ j, R.delta j ≤ 1 / 8646) (hnom : ∀ h, Λ * R.nominalRadius h ≤ r)
    (γ : ℝ → (H.stage i.succ).Carrier)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hclip : ∀ s, γ s = γ (projIcc (0 : ℝ) 1 zero_le_one s))
    (hRm : ∀ s ∈ Icc (0 : ℝ) 1,
      Real.sqrt (normSq0S (H.event i).outputMetric (γ s) 4
        (metricRm04At (H.event i).outputMetric (γ s))) ≤ K / r ^ 2)
    (x : (H.event i).incoming.terminalRegularOpen)
    (hcross : (H.event i).RegularCrossing x.val (γ 0)) :
    ∃ η : ℝ → (H.event i).incoming.terminalRegularOpen,
      ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η ∧
      (∀ s, η s = η (projIcc (0 : ℝ) 1 zero_le_one s)) ∧ η 0 = x ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (H.event i).RegularCrossing (η s).val (γ s)) ∧
      metricPathELength (H.event i).terminal.metric η 0 1 =
        metricPathELength (H.event i).outputMetric γ 0 1 ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Real.sqrt (normSq0S (H.event i).terminal.metric (η s) 4
          (metricRm04At (H.event i).terminal.metric (η s))) ≤ K / r ^ 2 := by
  let U := γ '' Icc (0 : ℝ) 1
  have hU : IsPreconnected U := isPreconnected_Icc.image _ hγ.continuous.continuousOn
  have hscalar : ∀ z ∈ U, metricScalarAt (H.event i).outputMetric z ≤ (9 * K) / r ^ 2 := by
    rintro z ⟨s, hs, rfl⟩
    exact scalar_le_nine_rm_bound _ _ _ (hRm s hs)
  obtain ⟨E, hUE, _, hEcross, _⟩ := outgoing_survivor_chart_of_nominal_threshold R
    hr hΛ hKΛ hδ hnom hU hscalar ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ hcross
  let η : ℝ → (H.event i).incoming.terminalRegularOpen := (E.symm : _ → _) ∘ γ
  have htarget (s : ℝ) : γ s ∈ E.target := by
    apply hUE
    exact ⟨projIcc 0 1 zero_le_one s, (projIcc 0 1 zero_le_one s).property, (hclip s).symm⟩
  have hη : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 η := by
    rw [← contMDiffOn_univ]
    exact (E.symm.contMDiffOn_toFun.of_le (by simp)).comp hγ.contMDiffOn (fun s _ => htarget s)
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, (H.event i).RegularCrossing (η s).val (γ s) :=
    fun s hs => hEcross (γ s) ⟨s, hs, rfl⟩
  refine ⟨η, hη, fun s => congrArg E.symm (hclip s),
    Subtype.ext ((H.event i).regularCrossing_left_unique (hc 0 ⟨le_rfl, zero_le_one⟩) hcross), hc, ?_, ?_⟩
  · rw [metricPathELength_eq, metricPathELength_eq]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have heventually : ∀ᶠ z in 𝓝 s, (H.event i).RegularCrossing (η z).val (γ z) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
      exact hc z hz
    have hm := (H.event i).metric_inner_eq_of_eventually_regularCrossing η γ
      (hη.mdifferentiableAt (by norm_num)) heventually (1 : ℝ) (1 : ℝ)
    exact congrArg (fun z : ℝ => ENNReal.ofReal (Real.sqrt z)) hm.symm
  · intro s hs
    exact (congrArg Real.sqrt (EventData.MetricCutCapEvent.RegularCrossing.rmNormSq_eq
      (H.event i) (p := η s) (hc s hs))).trans_le (hRm s hs)

end DifferentialGeometry.RicciFlow.LongTime
