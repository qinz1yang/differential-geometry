module

public import DifferentialGeometry.Geometry.Comparison.FiniteMetric.FirstVariation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Analysis.Calculus

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem hasMFDerivAt_extChartAt_symm_line (b : M) {z : M} (hz : z ∈ (chartAt H b).source)
    (w : E) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => (extChartAt I b).symm (extChartAt I b z + t • w)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((trivializationAt E (TangentSpace I) b).symmL ℝ z w)) := by
  set φ := extChartAt I b with hφ
  have hzs : z ∈ φ.source := by rw [hφ, extChartAt_source]; exact hz
  have hy₀ : φ z ∈ φ.target := φ.map_source hzs
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ z) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := b) hy₀
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hmd : mfderiv 𝓘(ℝ, E) I φ.symm (φ z) =
      (trivializationAt E (TangentSpace I) b).symmL ℝ z := by
    rw [TangentBundle.symmL_trivializationAt hz, ModelWithCorners.Boundaryless.range_eq_univ,
      mfderivWithin_univ]
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => φ z + t • w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight w) := by
    refine hasMFDerivAt_iff_hasFDerivAt.mpr ?_
    have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (φ z)
    rw [one_smul] at this
    exact this.hasFDerivAt
  have hsymm' : HasMFDerivAt 𝓘(ℝ, E) I φ.symm (φ z + (0 : ℝ) • w)
      (mfderiv 𝓘(ℝ, E) I φ.symm (φ z)) := by
    rw [zero_smul, add_zero]; exact hsymm.hasMFDerivAt
  refine (hsymm'.comp 0 hline).congr_mfderiv ?_
  rw [hmd]
  ext
  change (trivializationAt E (TangentSpace I) b).symmL ℝ z
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) w) 1) =
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
      ((trivializationAt E (TangentSpace I) b).symmL ℝ z w)) 1
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul, one_smul]

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

variable {r : ℕ∞}

theorem eventually_infDist_chart_increment_le_finite [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) (b : M) {z : M}
    (hz : z ∈ (chartAt H b).source) (hzY : z ∉ Y) (w : E) {c : ℝ}
    (hc : ∀ u ∈ finiteMinimizingDirectionsTo g Y z,
      -g.inner z u ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Metric.infDist ((extChartAt I b).symm (extChartAt I b z + t • w)) Y -
        Metric.infDist z Y ≤ t * c := by
  obtain ⟨u, hu⟩ := (finiteMinimizingDirectionsTo_nonempty_isCompact g hr hnorm hY hYne z).1
  have hzs : z ∈ (extChartAt I b).source := by rw [extChartAt_source]; exact hz
  exact eventually_infDist_sub_le_finite_of_eq g hr hnorm hY hYne
    (γ := fun t : ℝ => (extChartAt I b).symm (extChartAt I b z + t • w))
    (by simp only [zero_smul, add_zero]; exact (extChartAt I b).left_inv hzs)
    (hasMFDerivAt_extChartAt_symm_line b hz w) hzY hu (hc u hu)

omit [NeZero (Module.finrank ℝ E)] in
theorem eventually_finiteMinimizingDirectionsTo_chart_close [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) (b : M) {u₀ : TangentSpace I b} {a : ℝ}
    (hclose : ∀ u ∈ finiteMinimizingDirectionsTo g Y b,
      Real.sqrt (g.inner b (u - u₀) (u - u₀)) < a) :
    ∀ᶠ z in 𝓝 b, ∀ u ∈ finiteMinimizingDirectionsTo g Y z, ∀ w : E,
      |g.inner z u ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) - g.inner b u₀ w| ≤
        a * finiteMetricSeminormAt g b w := by
  set T := trivializationAt E (TangentSpace I) b with hT
  set N := finiteMetricSeminormAt g b with hN
  have hbase : ∀ z : M, z ∈ T.baseSet ↔ z ∈ (chartAt H b).source := by
    intro z; rw [hT, TangentBundle.trivializationAt_baseSet]
  obtain ⟨c₀, hc₀, hc₀N⟩ := exists_mul_norm_le_finiteMetricSeminormAt g b
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨z, hzlim, hbad⟩ := exists_seq_forall_of_frequently hcon
  push Not at hbad
  choose u hu w hlt using hbad
  have hwpos : ∀ n, 0 < N (w n) := by
    intro n
    rcases (apply_nonneg N (w n)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hw0 : w n = 0 := by
        by_contra hne
        have := Real.sqrt_pos.mpr (g.pos b (w n) hne)
        exact this.ne' (h.symm.trans rfl)
      have e1 : T.symmL ℝ (z n) (w n) = 0 := by rw [hw0, map_zero]
      have e2 : g.inner (z n) (u n) (T.symmL ℝ (z n) (w n)) = 0 := by rw [e1, map_zero]
      have e3 : g.inner b u₀ (w n) = 0 := by rw [hw0]; exact (finiteMetricFormAt g b u₀).map_zero
      have := hlt n
      rw [e2, e3, sub_zero, abs_zero, ← h, mul_zero] at this
      exact lt_irrefl 0 this
  set w' : ℕ → E := fun n => (N (w n))⁻¹ • w n with hw'
  have hNw' : ∀ n, N (w' n) = 1 := fun n => by
    rw [hw', map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos (hwpos n),
      inv_mul_cancel₀ (hwpos n).ne']
  have hlt' : ∀ n, a < |g.inner (z n) (u n) (T.symmL ℝ (z n) (w' n)) - g.inner b u₀ (w' n)| := by
    intro n
    have e : g.inner (z n) (u n) (T.symmL ℝ (z n) (w' n)) - g.inner b u₀ (w' n) =
        (N (w n))⁻¹ * (g.inner (z n) (u n) (T.symmL ℝ (z n) (w n)) - g.inner b u₀ (w n)) := by
      rw [hw']
      change g.inner (z n) (u n) (T.symmL ℝ (z n) ((N (w n))⁻¹ • w n)) -
        finiteMetricFormAt g b u₀ ((N (w n))⁻¹ • w n) = _
      rw [map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      change (N (w n))⁻¹ * g.inner (z n) (u n) (T.symmL ℝ (z n) (w n)) -
        (N (w n))⁻¹ * finiteMetricFormAt g b u₀ (w n) = (N (w n))⁻¹ *
          (g.inner (z n) (u n) (T.symmL ℝ (z n) (w n)) - finiteMetricFormAt g b u₀ (w n))
      ring
    rw [e, abs_mul, abs_inv, abs_of_pos (hwpos n), lt_inv_mul_iff₀ (hwpos n)]
    have := hlt n
    linarith [mul_comm a (N (w n))]
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hzlim.eventually (eventually_finite_chart_metric_comparison g b one_lt_two))
  set ũ : ℕ → E := fun n => T.continuousLinearMapAt ℝ (z (n + K)) (u (n + K)) with hũ
  have hsymm : ∀ n, T.symmL ℝ (z (n + K)) (ũ n) = u (n + K) := fun n =>
    T.symmL_continuousLinearMapAt ((hbase _).mpr (hK (n + K) (Nat.le_add_left K n)).1)
      (u (n + K))
  set R : ℝ := Real.sqrt 2 / c₀ + 1 / c₀ with hR
  have hbd : ∀ n, (ũ n, w' (n + K)) ∈ Metric.closedBall ((0 : E), (0 : E)) R := by
    intro n
    have hgood := hK (n + K) (Nat.le_add_left K n)
    have h1 := (hgood.2 (ũ n)).1
    rw [hsymm n, (hu (n + K)).1, mul_one] at h1
    have h2 : ‖ũ n‖ ≤ Real.sqrt 2 / c₀ := by
      rw [le_div_iff₀ hc₀]
      calc ‖ũ n‖ * c₀ = c₀ * ‖ũ n‖ := mul_comm _ _
        _ ≤ N (ũ n) := hc₀N _
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt h1
    have h3 : ‖w' (n + K)‖ ≤ 1 / c₀ := by
      rw [le_div_iff₀ hc₀]
      calc ‖w' (n + K)‖ * c₀ = c₀ * ‖w' (n + K)‖ := mul_comm _ _
        _ ≤ N (w' (n + K)) := hc₀N _
        _ = 1 := hNw' _
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
    have h4 : 0 ≤ Real.sqrt 2 / c₀ := by positivity
    have h5 : 0 ≤ 1 / c₀ := by positivity
    exact max_le (by linarith) (by linarith)
  obtain ⟨⟨uInf, wInf⟩, -, ψ, hψ, hψlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hbd
  have hψ1 : Tendsto (fun n => ũ (ψ n)) atTop (𝓝 uInf) := (continuous_fst.tendsto _).comp hψlim
  have hψ2 : Tendsto (fun n => w' (ψ n + K)) atTop (𝓝 wInf) :=
    (continuous_snd.tendsto _).comp hψlim
  have hzψ : Tendsto (fun n => z (ψ n + K)) atTop (𝓝 b) :=
    hzlim.comp ((tendsto_add_atTop_nat K).comp hψ.tendsto_atTop)
  have hplim : Tendsto (fun n => (⟨z (ψ n + K), u (ψ n + K)⟩ : TangentBundle I M)) atTop
      (𝓝 (⟨b, uInf⟩ : TangentBundle I M)) := by
    have hcont : ContinuousAt (fun p : M × E => (⟨p.1, T.symmL ℝ p.1 p.2⟩ : TangentBundle I M))
        (b, uInf) :=
      (continuousOn_trivializationAt_symm (I := I) b).continuousAt
        (prod_mem_nhds ((chartAt H b).open_source.mem_nhds (mem_chart_source H b)) univ_mem)
    have h2 := hcont.tendsto.comp (hzψ.prodMk_nhds hψ1)
    have hsx : T.symmL ℝ b uInf = uInf := trivializationAt_symmL_self b uInf
    rw [hsx] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hsymm (ψ n)]
  have huInf : uInf ∈ finiteMinimizingDirectionsTo g Y b :=
    mem_finiteMinimizingDirectionsTo_of_tendsto g hr hnorm hY
      (p := fun n => (⟨z (ψ n + K), u (ψ n + K)⟩ : TangentBundle I M)) (fun n => hu _) hplim
  have hNwInf : N wInf = 1 := by
    have h := ((continuous_finiteMetricSeminormAt g b).tendsto wInf).comp hψ2
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun n => (hNw' (ψ n + K)).symm)
  have hG : ContinuousAt (fun p : M × E × E => g.inner p.1 (T.symmL ℝ p.1 p.2.1)
      (T.symmL ℝ p.1 p.2.2)) (b, uInf, wInf) := by
    have hsrc : (chartAt H b).source ×ˢ (univ : Set (E × E)) ∈ 𝓝 (b, uInf, wInf) :=
      prod_mem_nhds ((chartAt H b).open_source.mem_nhds (mem_chart_source H b)) univ_mem
    have hS := continuousOn_trivializationAt_symm (I := I) b
    have hv : ContinuousOn (fun p : M × E × E => (⟨p.1, T.symmL ℝ p.1 p.2.1⟩ : TangentBundle I M))
        ((chartAt H b).source ×ˢ univ) :=
      hS.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hw : ContinuousOn (fun p : M × E × E => (⟨p.1, T.symmL ℝ p.1 p.2.2⟩ : TangentBundle I M))
        ((chartAt H b).source ×ˢ univ) :=
      hS.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact (continuousOn_finiteInner_of_bundle (g := g) (b := fun p : M × E × E => p.1)
      (v := fun p => T.symmL ℝ p.1 p.2.1) (w := fun p => T.symmL ℝ p.1 p.2.2) hv hw).continuousAt
        hsrc
  have hGlim := hG.tendsto.comp (hzψ.prodMk_nhds (hψ1.prodMk_nhds hψ2))
  have hu₀lim : Tendsto (fun n => g.inner b u₀ (w' (ψ n + K))) atTop (𝓝 (g.inner b u₀ wInf)) :=
    ((finiteMetricFormAt g b u₀).continuous.tendsto wInf).comp hψ2
  have hval : g.inner b (T.symmL ℝ b uInf) (T.symmL ℝ b wInf) = g.inner b uInf wInf := by
    rw [trivializationAt_symmL_self, trivializationAt_symmL_self]
  have hlim := (hGlim.sub hu₀lim).abs
  simp only [Function.comp_def, hval] at hlim
  have hge : a ≤ |g.inner b uInf wInf - g.inner b u₀ wInf| := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    have := hlt' (ψ n + K)
    rw [← hsymm (ψ n)] at this
    exact this.le
  obtain ⟨uT, huT⟩ : ∃ uT : TangentSpace I b, uT = uInf := ⟨uInf, rfl⟩
  have hcs : |g.inner b uT wInf - g.inner b u₀ wInf| ≤
      Real.sqrt (g.inner b (uT - u₀) (uT - u₀)) * N wInf := by
    have e : g.inner b uT wInf - g.inner b u₀ wInf = g.inner b (uT - u₀) wInf := by
      rw [map_sub]; rfl
    rw [e]
    exact abs_finite_inner_le g b _ _
  rw [hNwInf, mul_one] at hcs
  have := hclose uT (huT ▸ huInf)
  rw [← huT] at hge
  linarith

theorem exists_ball_finiteSeminormAt_chart_sub_le [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (b : M) {κ : ℝ} (hκ : 1 < κ) :
    ∃ r₀ > 0, Metric.ball b r₀ ⊆ (chartAt H b).source ∧
      ∀ x ∈ Metric.ball b r₀, ∀ x' ∈ Metric.ball b r₀,
        finiteMetricSeminormAt g b (extChartAt I b x' - extChartAt I b x) ≤ κ * dist x x' := by
  have hr1 : 1 ≤ r := one_le_two.trans hr
  set T := trivializationAt E (TangentSpace I) b with hT
  have hbase : ∀ z : M, z ∈ T.baseSet ↔ z ∈ (chartAt H b).source := by
    intro z; rw [hT, TangentBundle.trivializationAt_baseSet]
  have hκ2 : 1 < κ ^ 2 := by nlinarith
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.mp (eventually_finite_chart_metric_comparison g b hκ2)
  refine ⟨ε / 3, by positivity, fun z hz => (hball (_root_.Metric.ball_subset_ball (by linarith) hz)).1,
    fun x hx x' hx' => ?_⟩
  have hκpos : 0 < κ := lt_trans zero_lt_one hκ
  set D := dist x x' with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have hDlt : D < 2 * (ε / 3) := by
    have h1 := dist_triangle x b x'
    rw [Metric.mem_ball] at hx hx'
    rw [dist_comm b x'] at h1
    linarith
  obtain ⟨u, hu1, -, hend⟩ := exists_unit_segment_expMap g hr hnorm x x'
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, v = D • u := ⟨_, rfl⟩
  set p : TangentBundle I M := ⟨x, v⟩ with hp
  have hdom : ∀ t : ℝ, (p, t) ∈ g.geodesicFlowDomain := by
    rw [g.geodesicFlowDomain_eq_univ hr hnorm]; exact fun _ => mem_univ _
  set γ : ℝ → M := fun t => (g.geodesicFlow p t).proj with hγ
  have hγexp : ∀ t, γ t = g.expMap (⟨x, t • v⟩ : TangentBundle I M) := fun t =>
    (g.expMap_smul_eq_proj_geodesicFlow hr1 x v t (hdom t)).symm
  have hγ0 : γ 0 = x := by rw [hγexp, zero_smul]; exact g.expMap_zero hr1 x
  have hγ1 : γ 1 = x' := by rw [hγexp, one_smul, hv]; exact hend
  have hvv : g.inner x v v = D ^ 2 := by
    rw [hv]; erw [finite_inner_smul_self g x D u]; rw [hu1, mul_one]
  have hγV : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball b ε := by
    intro t ht
    have h := g.dist_expMap_smul_le_of_completeSpace hr1 hnorm v 0 t
    rw [zero_smul, g.expMap_zero hr1 x, ← hγexp, hvv, Real.sqrt_sq hD0, sub_zero,
      abs_of_nonneg ht.1] at h
    have hxt : dist x (γ t) ≤ D := h.trans (by nlinarith [ht.2])
    rw [Metric.mem_ball] at hx ⊢
    have := dist_triangle (γ t) x b
    rw [dist_comm (γ t) x] at this
    linarith
  set φ := extChartAt I b with hφ
  set V₀ : E := φ x' - φ x with hV₀
  set N := finiteMetricSeminormAt g b with hN
  let L₀ : E →L[ℝ] ℝ := finiteMetricFormAt g b V₀
  let ψ : ℝ → ℝ := fun t => L₀ (φ (γ t))
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (L₀ (T (g.geodesicFlow p t)).2) t := by
    intro t ht
    have hz : γ t ∈ (chartAt H b).source := (hball (hγV t ht)).1
    have h1 := g.hasMFDerivAt_geodesicFlow_proj hr1 (hdom t)
    have h2 : HasMFDerivAt I 𝓘(ℝ, E) φ (γ t) (mfderiv I 𝓘(ℝ, E) φ (γ t)) :=
      (mdifferentiableAt_extChartAt hz).hasMFDerivAt
    have h3 : HasFDerivAt (fun σ => φ (γ σ))
        (show ℝ →L[ℝ] E from (mfderiv I 𝓘(ℝ, E) φ (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (g.geodesicFlow p t).snd)) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp (h2.comp t h1)
    have h4 := (L₀.hasFDerivAt.comp t h3).hasDerivAt
    refine HasDerivAt.congr_deriv h4 ?_
    change L₀ ((mfderiv I 𝓘(ℝ, E) φ (γ t))
      (((1 : ℝ →L[ℝ] ℝ).smulRight (g.geodesicFlow p t).snd) 1)) = _
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul, hφ,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hz]
    congr 1
    exact Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (trivializationAt E (TangentSpace I) b) ((hbase _).mpr hz) (g.geodesicFlow p t).snd
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖L₀ (T (g.geodesicFlow p t)).2‖ ≤ N V₀ * (κ * D) := by
    intro t ht
    have hz := hball (hγV t (Ico_subset_Icc_self ht))
    set w' : E := (T (g.geodesicFlow p t)).2 with hw'
    have hT' : T.symmL ℝ (γ t) w' = (g.geodesicFlow p t).snd := by
      rw [hw', ← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) T
        ((hbase _).mpr hz.1)]
      exact T.symmL_continuousLinearMapAt ((hbase _).mpr hz.1) _
    have hspeed : g.inner (γ t) (T.symmL ℝ (γ t) w') (T.symmL ℝ (γ t) w') = D ^ 2 := by
      rw [hT', g.inner_geodesicFlow_eq hr1 p t (hdom t)]; exact hvv
    have hcmp := (hz.2 w').1
    rw [hspeed] at hcmp
    have hNw : N w' ≤ κ * D := by
      rw [hN, finiteMetricSeminormAt_apply, Real.sqrt_le_left (mul_nonneg hκpos.le hD0)]
      calc g.inner b w' w' ≤ κ ^ 2 * D ^ 2 := hcmp
        _ = (κ * D) ^ 2 := by ring
    rw [Real.norm_eq_abs]
    calc |L₀ w'| = |g.inner b V₀ w'| := rfl
      _ ≤ N V₀ * N w' := abs_inner_le_finiteMetricSeminormAt g b V₀ w'
      _ ≤ N V₀ * (κ * D) := mul_le_mul_of_nonneg_left hNw (apply_nonneg _ _)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := ψ)
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound
  have hψ : ψ 1 - ψ 0 = N V₀ ^ 2 := by
    have e1 : ψ 1 - ψ 0 = L₀ V₀ := by
      change L₀ (φ (γ 1)) - L₀ (φ (γ 0)) = L₀ V₀
      rw [hγ0, hγ1, ← map_sub]
    rw [e1, hN, finiteMetricSeminormAt_sq]
    rfl
  rw [hψ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hmv
  have hN0 := apply_nonneg N V₀
  have hKD : 0 ≤ κ * D := mul_nonneg hκpos.le hD0
  refine le_of_not_gt fun hcon => ?_
  nlinarith

theorem exists_local_distance_approximation_finite [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y U : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty)
    (hU : IsOpen U) (hUY : Disjoint U Y) {θ L : ℝ} (hθL : 2 * θ < L)
    (hdiam : ∀ q ∈ U, ∀ u ∈ finiteMinimizingDirectionsTo g Y q,
      ∀ u' ∈ finiteMinimizingDirectionsTo g Y q, Real.sqrt (g.inner q (u - u') (u - u')) < θ)
    {b : M} (hb : b ∈ U) :
    ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧
      ∀ η > 0, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' W ∧
        (∀ x ∈ W, |f' x - Metric.infDist x Y| ≤ η) ∧
        ∀ x ∈ W, ∀ x' ∈ W, |(f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)| ≤
          L * dist x x' := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have hnot : ∀ q ∈ U, q ∉ Y := fun q hq => Set.disjoint_left.mp hUY hq
  obtain ⟨u₀, hu₀⟩ := (finiteMinimizingDirectionsTo_nonempty_isCompact g hr hnorm hY hYne b).1
  have hθpos : 0 < θ := by
    have := hdiam b hb u₀ hu₀ u₀ hu₀
    simpa using this
  set a : ℝ := (2 * θ + L) / 4 with ha
  have hθa : θ < a := by rw [ha]; linarith
  have hapos : 0 < a := hθpos.trans hθa
  set κ : ℝ := L / (2 * a) with hκ
  have hκ1 : 1 < κ := by
    rw [hκ, one_lt_div (by positivity)]
    rw [ha]; linarith
  have h2aκ : 2 * a * κ = L := by rw [hκ]; field_simp
  set N := finiteMetricSeminormAt g b with hN
  set φ := extChartAt I b with hφ
  set ℓ : E →L[ℝ] ℝ := -finiteMetricFormAt g b u₀ with hℓ
  have husc := eventually_finiteMinimizingDirectionsTo_chart_close g hr hnorm hY b (u₀ := u₀)
    (a := a) (fun u hu => (hdiam b hb u hu u₀ hu₀).trans hθa)
  obtain ⟨r₁, hr₁, hr₁src, hchart⟩ := exists_ball_finiteSeminormAt_chart_sub_le g hr hnorm b hκ1
  set A : Set M := {z | z ∈ U ∧ z ∈ (chartAt H b).source ∧
    ∀ u ∈ finiteMinimizingDirectionsTo g Y z, ∀ w : E,
      |g.inner z u ((trivializationAt E (TangentSpace I) b).symmL ℝ z w) -
          g.inner b u₀ w| ≤ a * N w} with hA
  have hAnhds : A ∈ 𝓝 b := by
    filter_upwards [hU.mem_nhds hb, (chartAt H b).open_source.mem_nhds (mem_chart_source H b),
      husc] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hpre : φ.target ∩ φ.symm ⁻¹' A ∈ 𝓝 (φ b) :=
    inter_mem (extChartAt_target_mem_nhds b)
      ((continuousAt_extChartAt_symm b).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.mp hpre
  set B : Set E := Metric.ball (φ b) ρ₀ with hB
  let h : E → ℝ := fun y => Metric.infDist (φ.symm y) Y - ℓ y
  have hcont : ContinuousOn h B := by
    refine ContinuousOn.sub ?_ ℓ.continuous.continuousOn
    exact ((Metric.continuous_infDist_pt Y).comp_continuousOn
      (continuousOn_extChartAt_symm b)).mono (fun y hy => (hball hy).1)
  have hdini : ∀ y ∈ B, ∀ w : E, ∀ c, a * N w < c →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), h (y + t • w) - h y ≤ t * c := by
    intro y hy w c hc
    obtain ⟨hyt, hyA⟩ := hball hy
    set z := φ.symm y with hz
    have hφz : φ z = y := φ.right_inv hyt
    have hzsrc : z ∈ (chartAt H b).source := hyA.2.1
    have hev := eventually_infDist_chart_increment_le_finite g hr hnorm hY hYne b hzsrc
      (hnot z hyA.1) w (c := c + ℓ w) (by
        intro u hu
        have h1 := hyA.2.2 u hu w
        have h2 : ℓ w = -g.inner b u₀ w := rfl
        rw [h2]
        have h3 := (abs_le.mp h1).1
        linarith)
    filter_upwards [hev] with t ht
    rw [hφz] at ht
    simp only [h, map_add, map_smul, smul_eq_mul]
    linarith
  have hlip := abs_sub_le_seminorm_of_eventually_increment_le N (convex_ball _ _) hcont hdini
  refine ⟨(chartAt H b).source ∩ φ ⁻¹' Metric.ball (φ b) (ρ₀ / 2) ∩ Metric.ball b r₁,
    ((isOpen_extChartAt_preimage b Metric.isOpen_ball).inter Metric.isOpen_ball),
    ⟨⟨mem_chart_source H b, Metric.mem_ball_self (by positivity)⟩, Metric.mem_ball_self hr₁⟩,
    ?_, ?_, ?_⟩
  · intro x hx
    have hxs : x ∈ φ.source := by rw [hφ, extChartAt_source]; exact hx.1.1
    have hmem : φ x ∈ B := _root_.Metric.ball_subset_ball (by linarith) hx.1.2
    have := (hball hmem).2
    rw [Set.mem_preimage, φ.left_inv hxs] at this
    exact this.1
  · exact (isCompact_closedBall b r₁).of_isClosed_subset isClosed_closure
      ((closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall)
  · intro η hη
    set C : ℝ := Real.sqrt ‖finiteMetricFormAt g b‖ with hC
    have hC0 : 0 ≤ C := Real.sqrt_nonneg _
    set r : ℝ := min (ρ₀ / 2) (η / (a * C + 1)) with hr
    have hrpos : 0 < r := lt_min (by positivity) (by positivity)
    have hδ : ∀ z : E, ‖z‖ ≤ r → N z ≤ C * r := fun z hz =>
      (finiteMetricSeminormAt_le_mul_norm g b z).trans (mul_le_mul_of_nonneg_left hz hC0)
    obtain ⟨h', hsmooth, hl, hv⟩ := exists_contDiff_seminorm_lipschitz_approx N
      (finiteMetricSeminormAt_le_mul_norm g b) hapos.le hlip hrpos hδ
    have haδ : a * (C * r) ≤ η := by
      have hr2 : r ≤ η / (a * C + 1) := min_le_right _ _
      have h1 : a * C * r ≤ a * C * (η / (a * C + 1)) :=
        mul_le_mul_of_nonneg_left hr2 (by positivity)
      have h2 : a * C * (η / (a * C + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hsub : ∀ x ∈ (chartAt H b).source ∩ φ ⁻¹' Metric.ball (φ b) (ρ₀ / 2) ∩
        Metric.ball b r₁, Metric.closedBall (φ x) r ⊆ B := by
      intro x hx y hy
      rw [Metric.mem_closedBall] at hy
      have h1 : dist (φ x) (φ b) < ρ₀ / 2 := hx.1.2
      have h2 : r ≤ ρ₀ / 2 := min_le_left _ _
      rw [hB, Metric.mem_ball]
      linarith [dist_triangle y (φ x) (φ b)]
    have hhx : ∀ x ∈ (chartAt H b).source, h (φ x) = Metric.infDist x Y - ℓ (φ x) := by
      intro x hx
      have hxs : x ∈ φ.source := by rw [hφ, extChartAt_source]; exact hx
      simp only [h, φ.left_inv hxs]
    refine ⟨fun x => h' (φ x) + ℓ (φ x), ?_, ?_, ?_⟩
    · have hs : ContDiff ℝ ∞ (fun y => h' y + ℓ y) := hsmooth.add ℓ.contDiff
      exact hs.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono
        (fun x hx => hx.1.1))
    · intro x hx
      have := hv (φ x) (hsub x hx)
      rw [hhx x hx.1.1] at this
      calc |h' (φ x) + ℓ (φ x) - Metric.infDist x Y|
          = |h' (φ x) - (Metric.infDist x Y - ℓ (φ x))| := by ring_nf
        _ ≤ a * (C * r) := this
        _ ≤ η := haδ
    · intro x hx x' hx'
      have h1 := hl (φ x) (φ x') (hsub x hx) (hsub x' hx')
      have h2 := hlip (φ x) ((hsub x hx) (Metric.mem_closedBall_self hrpos.le))
        (φ x') ((hsub x' hx') (Metric.mem_closedBall_self hrpos.le))
      rw [hhx x hx.1.1, hhx x' hx'.1.1] at h2
      have h3 := hchart x' hx'.2 x hx.2
      rw [dist_comm x' x] at h3
      calc |(h' (φ x) + ℓ (φ x) - Metric.infDist x Y) -
            (h' (φ x') + ℓ (φ x') - Metric.infDist x' Y)|
          = |(h' (φ x) - h' (φ x')) -
              ((Metric.infDist x Y - ℓ (φ x)) - (Metric.infDist x' Y - ℓ (φ x')))| := by
            ring_nf
        _ ≤ |h' (φ x) - h' (φ x')| +
              |(Metric.infDist x Y - ℓ (φ x)) - (Metric.infDist x' Y - ℓ (φ x'))| := abs_sub _ _
        _ ≤ a * N (φ x - φ x') + a * N (φ x - φ x') := add_le_add h1 h2
        _ = 2 * a * N (φ x - φ x') := by ring
        _ ≤ 2 * a * (κ * dist x x') := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = L * dist x x' := by rw [← h2aκ]; ring

end Bundle.ContMDiffRiemannianMetric
section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian Bundle.ContMDiffRiemannianMetric

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

open DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M] in
variable (I) in
include I in
private theorem exists_riemannian_segment_of_isRiemannianManifold [CompleteSpace M] (x y : M) :
    ∃ c : ℝ → M, Continuous c ∧ c 0 = x ∧ c 1 = y ∧
      ∀ s t, s ≤ t → dist (c s) (c t) ≤ dist x y * (t - s) := by
  obtain ⟨c₀, hc0, hc1, hseg⟩ := Manifold.exists_unit_speed_segment_of_isRiemannianManifold I x y
  set D := dist x y with hD
  have hD0 : 0 ≤ D := dist_nonneg
  set cl : ℝ → ℝ := fun t => D * max 0 (min 1 t) with hcl
  have hclmem : ∀ t, cl t ∈ Icc 0 D := fun t => by
    refine ⟨mul_nonneg hD0 (le_max_left _ _), ?_⟩
    have : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith
  have hc₀cont : ContinuousOn c₀ (Icc 0 D) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht => ?_).continuousOn
    rw [hseg s hs t ht, NNReal.coe_one, one_mul, Real.dist_eq]
  have hclc : Continuous cl := continuous_const.mul
    (continuous_const.max (continuous_const.min continuous_id))
  refine ⟨fun t => c₀ (cl t), hc₀cont.comp_continuous hclc hclmem, ?_, ?_, fun s t hst => ?_⟩
  · simp only [hcl, min_eq_right zero_le_one, max_self, mul_zero]; exact hc0
  · simp only [hcl, min_self, max_eq_right zero_le_one, mul_one]; exact hc1
  · rw [hseg _ (hclmem s) _ (hclmem t)]
    have hmono : max 0 (min 1 s) ≤ max 0 (min 1 t) :=
      max_le_max le_rfl (min_le_min le_rfl hst)
    have hlip : max 0 (min 1 t) - max 0 (min 1 s) ≤ t - s := by
      rcases le_total t 0 with ht0 | ht0 <;> rcases le_total t 1 with ht1 | ht1 <;>
        rcases le_total s 0 with hs0 | hs0 <;> rcases le_total s 1 with hs1 | hs1 <;>
        simp [ht0, ht1, hs0, hs1] <;>
        linarith
    rw [abs_sub_comm, abs_of_nonneg (by simp only [hcl]; nlinarith)]
    simp only [hcl]
    nlinarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M] in
variable (I) in
include I in
private theorem connectedSpace_of_isRiemannianManifold_complete [CompleteSpace M] [Nonempty M] :
    ConnectedSpace M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine { isPreconnected_univ := ?_, toNonempty := ‹Nonempty M› }
  refine isPreconnected_of_forall x₀ fun y _ => ?_
  obtain ⟨c, hc, hc0, hc1, -⟩ := exists_riemannian_segment_of_isRiemannianManifold I x₀ y
  refine ⟨c '' Icc 0 1, subset_univ _, ⟨0, ⟨le_rfl, zero_le_one⟩, hc0⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, hc1⟩, ?_⟩
  exact (isPreconnected_Icc).image c hc.continuousOn

private theorem exists_lipschitzWith_of_contMDiff_hasCompactSupport_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hcs : HasCompactSupport ψ) :
    ∃ K : ℝ≥0, LipschitzWith K ψ := by
  have hloc : ∀ b : M, ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ ∃ K : ℝ≥0,
      ∀ x ∈ W, ∀ x' ∈ W, |ψ x - ψ x'| ≤ K * dist x x' := by
    intro b
    set φ := extChartAt I b with hφ
    have hcd : ContDiffAt ℝ 1 (ψ ∘ φ.symm) (φ b) := by
      have h : ContMDiffAt I 𝓘(ℝ, ℝ) 1 ψ b := (hψ b).of_le (by simp)
      rw [contMDiffAt_iff] at h
      have h2 := h.2
      rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h2
      simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, hφ, extChartAt_coe,
        extChartAt_coe_symm] using h2
    obtain ⟨K₁, t, ht, hlip⟩ := hcd.exists_lipschitzOnWith
    obtain ⟨c₀, hc₀, hc₀N⟩ := exists_mul_norm_le_finiteMetricSeminormAt g b
    obtain ⟨r₁, hr₁, hr₁src, hchart⟩ :=
      exists_ball_finiteSeminormAt_chart_sub_le g hr hnorm b (κ := 2) one_lt_two
    have hpre : φ ⁻¹' t ∈ 𝓝 b := (continuousAt_extChartAt b).preimage_mem_nhds ht
    obtain ⟨W, hWsub, hWo, hbW⟩ := _root_.mem_nhds_iff.mp (inter_mem hpre (Metric.ball_mem_nhds b hr₁))
    refine ⟨W, hWo, hbW, ⟨K₁ * (2 / c₀), by positivity⟩, fun x hx x' hx' => ?_⟩
    have hxs : x ∈ φ.source := by rw [hφ, extChartAt_source]; exact hr₁src (hWsub hx).2
    have hx's : x' ∈ φ.source := by rw [hφ, extChartAt_source]; exact hr₁src (hWsub hx').2
    have h1 := hlip.dist_le_mul (φ x) (hWsub hx).1 (φ x') (hWsub hx').1
    simp only [Function.comp_apply, φ.left_inv hxs, φ.left_inv hx's, dist_eq_norm] at h1
    have h2 := hchart x' (hWsub hx').2 x (hWsub hx).2
    have h3 : c₀ * ‖φ x - φ x'‖ ≤ 2 * dist x x' := by
      rw [dist_comm x' x] at h2
      exact (hc₀N _).trans h2
    have h4 : ‖φ x - φ x'‖ ≤ 2 / c₀ * dist x x' := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
    calc |ψ x - ψ x'| ≤ K₁ * ‖φ x - φ x'‖ := h1
      _ ≤ K₁ * (2 / c₀ * dist x x') := mul_le_mul_of_nonneg_left h4 K₁.coe_nonneg
      _ = (K₁ * (2 / c₀)) * dist x x' := by ring
  choose W hWo hbW K hK using hloc
  obtain ⟨t, -, ht⟩ := hcs.isCompact.elim_nhds_subcover W (fun b _ => (hWo b).mem_nhds (hbW b))
  set L : ℝ≥0 := t.sup K with hL
  refine ⟨L, lipschitzWith_of_locally_of_segments
    (exists_riemannian_segment_of_isRiemannianManifold I) fun x => ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (ht hx)
    refine ⟨W b, (hWo b).mem_nhds hxb, fun y hy y' hy' => ?_⟩
    have hKL : (K b : ℝ) ≤ L := by exact_mod_cast Finset.le_sup hb
    exact (hK b y hy y' hy').trans (mul_le_mul_of_nonneg_right hKL dist_nonneg)
  · refine ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx, fun y hy y' hy' => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hy', sub_zero,
      abs_zero]
    positivity

theorem exists_smoothing_of_local_approximations_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {f : M → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {U C : Set M} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) {Ld La : ℝ}
    (hLd : 0 ≤ Ld)
    (hloc : ∀ b ∈ U, ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧
      ∀ η > 0, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' W ∧ (∀ x ∈ W, |f' x - f x| ≤ η) ∧
        (∀ x ∈ W, ∀ x' ∈ W, |(f' x - f x) - (f' x' - f x')| ≤ Ld * dist x x') ∧
        (∀ x ∈ W, ∀ x' ∈ W, |f' x - f' x'| ≤ La * dist x x'))
    {e ε' : ℝ} (he : 0 < e) (hε' : 0 < ε') :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - f x| < e) ∧ (∀ x, x ∉ U → F x = f x) ∧
      (∀ x y, |(F x - f x) - (F y - f y)| ≤ (Ld + ε') * dist x y) ∧
      (∀ x y, |F x - F y| ≤ (max (K : ℝ) La + ε') * dist x y) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨f, univ, isOpen_univ, subset_univ _, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim, fun x _ => rfl, fun x => (IsEmpty.false x).elim,
      fun x => (IsEmpty.false x).elim⟩
  have : ConnectedSpace M := connectedSpace_of_isRiemannianManifold_complete I
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  choose! W hWo hbW hWU hWc happ using hloc
  obtain ⟨C', hC'c, hCC', hC'U⟩ := exists_compact_between hC hU hCU
  obtain ⟨t, ht⟩ := hC'c.elim_finite_subcover (fun b : U => W b) (fun b => hWo b b.2)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hC'U hx⟩, hbW x (hC'U hx)⟩)
  let ι := {i : U // i ∈ t}
  let V : ι → Set M := fun i => W i.1.1
  have hVo : ∀ i, IsOpen (V i) := fun i => hWo _ i.1.2
  obtain ⟨ψ, hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hC'c.isClosed V hVo (by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  have hKψ : ∀ i : ι, ∃ Kψ : ℝ≥0, LipschitzWith Kψ (ψ i) := by
    intro i
    have hcs : HasCompactSupport (ψ i) :=
      (hWc _ i.1.2).of_isClosed_subset (isClosed_tsupport _) ((hψ i).trans subset_closure)
    exact exists_lipschitzWith_of_contMDiff_hasCompactSupport_finite g hr hnorm (ψ i).contMDiff hcs
  choose Kψ hKψ using hKψ
  set Ks : ℝ := ∑ i, (Kψ i : ℝ) with hKs
  have hKs0 : 0 ≤ Ks := Finset.sum_nonneg fun i _ => (Kψ i).coe_nonneg
  set η : ℝ := min (e / 2) (ε' / (Ks + 1)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηKs : η * Ks ≤ ε' := by
    have h1 : η ≤ ε' / (Ks + 1) := min_le_right _ _
    have h2 : η * Ks ≤ ε' / (Ks + 1) * Ks := mul_le_mul_of_nonneg_right h1 hKs0
    have h3 : ε' / (Ks + 1) * Ks ≤ ε' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have happ' : ∀ i : ι, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' (V i) ∧
      (∀ x ∈ V i, |f' x - f x| ≤ η) ∧
      (∀ x ∈ V i, ∀ x' ∈ V i, |(f' x - f x) - (f' x' - f x')| ≤ Ld * dist x x') ∧
      (∀ x ∈ V i, ∀ x' ∈ V i, |f' x - f' x'| ≤ La * dist x x') :=
    fun i => happ i.1.1 i.1.2 η hη
  choose fi hfism hficl hfid hfia using happ'
  have hsum1 : ∀ x ∈ C', ∑ i, ψ i x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]; exact ψ.sum_eq_one hx
  have hsumle : ∀ x, ∑ i, ψ i x ≤ 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact ψ.sum_le_one x
  have hzero : ∀ i x, x ∉ V i → ψ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hψ i h))
  have hmemV : ∀ i x, ψ i x ≠ 0 → x ∈ V i := fun i x hx =>
    hψ i (subset_tsupport _ hx)
  let F : M → ℝ := fun x => f x + ∑ i, ψ i x * (fi i x - f x)
  have hnbhd' : ∀ x, ∃ Vx ∈ 𝓝 x, ∀ i, ∀ y ∈ Vx,
      (x ∈ tsupport (ψ i) → y ∈ V i) ∧ (x ∉ tsupport (ψ i) → ψ i y = 0) := by
    intro x
    refine ⟨⋂ i, (if x ∈ tsupport (ψ i) then V i else (tsupport (ψ i))ᶜ),
      Filter.iInter_mem.mpr fun i => ?_, fun i y hy => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · split_ifs with h
      · exact (hVo i).mem_nhds (hψ i h)
      · exact (isClosed_tsupport _).isOpen_compl.mem_nhds h
    · have := mem_iInter.1 hy i
      simpa only [hi, ite_true] using this
    · have := mem_iInter.1 hy i
      simp only [hi, ite_false] at this
      exact image_eq_zero_of_notMem_tsupport this
  have hterm : ∀ x, ∃ Vx ∈ 𝓝 x, ∀ y ∈ Vx, ∀ y' ∈ Vx, ∀ i,
      |ψ i y * (fi i y - f y) - ψ i y' * (fi i y' - f y')| ≤
        ψ i y * (Ld * dist y y') + Kψ i * dist y y' * η ∧
      ψ i y * |fi i y - fi i y'| ≤ ψ i y * (La * dist y y') ∧
      |(ψ i y - ψ i y') * (fi i y' - f y')| ≤ Kψ i * dist y y' * η := by
    intro x
    obtain ⟨Vx, hVx, hcase⟩ := hnbhd' x
    refine ⟨Vx, hVx, fun y hy y' hy' i => ?_⟩
    have hd := dist_nonneg (x := y) (y := y')
    have hψy := ψ.nonneg i y
    have hKd : |ψ i y - ψ i y'| ≤ Kψ i * dist y y' := by
      rw [← Real.dist_eq]; exact (hKψ i).dist_le_mul y y'
    by_cases hx : x ∈ tsupport (ψ i)
    · have hyV := (hcase i y hy).1 hx
      have hy'V := (hcase i y' hy').1 hx
      have h1 := hfid i y hyV y' hy'V
      have h2 := hficl i y' hy'V
      have h3 := hfia i y hyV y' hy'V
      have hsplit : ψ i y * (fi i y - f y) - ψ i y' * (fi i y' - f y') =
          ψ i y * ((fi i y - f y) - (fi i y' - f y')) + (ψ i y - ψ i y') * (fi i y' - f y') := by
        ring
      have hprod : |(ψ i y - ψ i y') * (fi i y' - f y')| ≤ Kψ i * dist y y' * η := by
        rw [abs_mul]
        exact mul_le_mul hKd h2 (abs_nonneg _) (by positivity)
      refine ⟨?_, mul_le_mul_of_nonneg_left h3 hψy, hprod⟩
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ hprod)
      rw [abs_mul, abs_of_nonneg hψy]
      exact mul_le_mul_of_nonneg_left h1 hψy
    · have hz := (hcase i y hy).2 hx
      have hz' := (hcase i y' hy').2 hx
      refine ⟨?_, ?_, ?_⟩
      · rw [hz, hz']; simp only [zero_mul, sub_zero, abs_zero]; positivity
      · rw [hz]; simp
      · rw [hz, hz']; simp only [sub_zero, zero_mul, abs_zero]; positivity
  refine ⟨F, interior C', isOpen_interior, hCC', ?_, ?_, ?_, ?_, ?_⟩
  · have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ᶠ i, ψ i x • fi i x) :=
      ψ.contMDiff_finsum_smul fun i x hx =>
        (hfism i).contMDiffAt ((hVo i).mem_nhds (hψ i hx))
    refine hG.contMDiffOn.congr fun x hx => ?_
    have h1 := hsum1 x (interior_subset hx)
    simp only [F, finsum_eq_sum_of_fintype, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, h1, one_mul]
    ring
  · intro x
    have hle : |∑ i, ψ i x * (fi i x - f x)| ≤ ∑ i, ψ i x * η := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (ψ.nonneg i x)]
      by_cases h : ψ i x = 0
      · rw [h]; simp
      · exact mul_le_mul_of_nonneg_left (hficl i x (hmemV i x h)) (ψ.nonneg i x)
    have hle2 : ∑ i, ψ i x * η ≤ η := by
      rw [← Finset.sum_mul]
      nlinarith [hsumle x]
    have hηe : η < e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    simp only [F, add_sub_cancel_left]
    linarith
  · intro x hx
    have : ∀ i, ψ i x = 0 := fun i => hzero i x (fun h => hx (hWU _ i.1.2 h))
    simp only [F, this, zero_mul, Finset.sum_const_zero, add_zero]
  · have hL : LipschitzWith (Real.toNNReal (Ld + ε')) (fun x => F x - f x) := by
      refine lipschitzWith_of_locally_of_segments
        (exists_riemannian_segment_of_isRiemannianManifold I) fun x => ?_
      obtain ⟨Vx, hVx, hest⟩ := hterm x
      refine ⟨Vx, hVx, fun y hy y' hy' => ?_⟩
      rw [Real.coe_toNNReal _ (by positivity)]
      have hd := dist_nonneg (x := y) (y := y')
      simp only [F, add_sub_cancel_left]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => (hest y hy y' hy' i).1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      have h1 := hsumle y
      have h2 : (∑ i, ψ i y) * (Ld * dist y y') ≤ Ld * dist y y' := by
        have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hLd hd)
        linarith
      have h3 : (∑ i, (Kψ i : ℝ)) * dist y y' * η ≤ ε' * dist y y' := by
        rw [← hKs]
        nlinarith
      nlinarith
    intro x y
    have := hL.dist_le_mul x y
    rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this
  · have hL : LipschitzWith (Real.toNNReal (max (K : ℝ) La + ε')) F := by
      refine lipschitzWith_of_locally_of_segments
        (exists_riemannian_segment_of_isRiemannianManifold I) fun x => ?_
      obtain ⟨Vx, hVx, hest⟩ := hterm x
      refine ⟨Vx, hVx, fun y hy y' hy' => ?_⟩
      have hmax : 0 ≤ max (K : ℝ) La := le_max_of_le_left K.coe_nonneg
      rw [Real.coe_toNNReal _ (by positivity)]
      have hd := dist_nonneg (x := y) (y := y')
      have hS := hsumle y
      have hS0 : 0 ≤ ∑ i, ψ i y := Finset.sum_nonneg fun i _ => ψ.nonneg i y
      have hfy : |f y - f y'| ≤ K * dist y y' := by
        rw [← Real.dist_eq]; exact hf.dist_le_mul y y'
      have hexp : F y - F y' = (1 - ∑ i, ψ i y) * (f y - f y') +
          ∑ i, ψ i y * (fi i y - fi i y') + ∑ i, (ψ i y - ψ i y') * (fi i y' - f y') := by
        simp only [F, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        ring
      have hA : |(1 - ∑ i, ψ i y) * (f y - f y')| ≤ (1 - ∑ i, ψ i y) * (max (K : ℝ) La * dist y y') := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left (hfy.trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) hd)) (by linarith)
      have hB : |∑ i, ψ i y * (fi i y - fi i y')| ≤ (∑ i, ψ i y) * (max (K : ℝ) La * dist y y') := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (ψ.nonneg i y)]
        exact ((hest y hy y' hy' i).2.1).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) (ψ.nonneg i y))
      have hC3 : |∑ i, (ψ i y - ψ i y') * (fi i y' - f y')| ≤ ε' * dist y y' := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ => (hest y hy y' hy' i).2.2).trans ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← hKs]
        nlinarith
      rw [hexp]
      calc |(1 - ∑ i, ψ i y) * (f y - f y') + ∑ i, ψ i y * (fi i y - fi i y') +
            ∑ i, (ψ i y - ψ i y') * (fi i y' - f y')|
          ≤ |(1 - ∑ i, ψ i y) * (f y - f y')| + |∑ i, ψ i y * (fi i y - fi i y')| +
            |∑ i, (ψ i y - ψ i y') * (fi i y' - f y')| := abs_add_three _ _ _
        _ ≤ (1 - ∑ i, ψ i y) * (max (K : ℝ) La * dist y y') +
            (∑ i, ψ i y) * (max (K : ℝ) La * dist y y') + ε' * dist y y' := by linarith
        _ = (max (K : ℝ) La + ε') * dist y y' := by ring
    intro x y
    have := hL.dist_le_mul x y
    rwa [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at this

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
end
end
