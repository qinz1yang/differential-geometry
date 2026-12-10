module

public import DifferentialGeometry.Geometry.Curvature.Family.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompactCapMetricLimit
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardMaximalExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformRestart

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology BigOperators ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3 := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E4 := EuclideanSpace ℝ (Fin 4)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.S3 := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E4) 1

private theorem cap_ricciNorm_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := 𝓡 3) (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.S3))
    (t : ℝ) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.S3) (B : ℝ)
    (hR : Real.sqrt (normSq0S (S.metric t) y 4 (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t 0 y)) ≤ B) :
    DifferentialGeometry.Geometry.Metric.Family.ricciNorm S t y ≤ 81 * B ^ 2 := by
  have hRsq := (Real.sqrt_le_iff.mp hR).2
  have hh := DifferentialGeometry.Geometry.Metric.Family.ricTower_normSq_le S t 0 y
  norm_num only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    Nat.reduceAdd, pow_succ, pow_zero] at hh
  change DifferentialGeometry.Geometry.Metric.Family.ricciNorm S t y ≤ 81 *
    normSq0S (S.metric t) y 4 (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t 0 y) at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hRsq (by norm_num))

theorem exists_uniform_bounded_complete_cap_limit :
    ∃ τ : ℝ, 0 < τ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ _north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.S3,
    ∃ g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3,
      g 0 = DifferentialGeometry.Geometry.Neck.metric ∧ (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (g t)) ∧
      (∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
          (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3 (TangentSpace (𝓡 3)) x₀).baseSet)) ∧
      (∀ t ∈ Ioo 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (v w : TangentSpace (𝓡 3) x),
        HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) ∧
      ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3,
        Real.sqrt (normSq0S (g t) x 4 (metricRm04 (g t) x)) ≤ K := by
  obtain ⟨τ, hτ, B, hB, hdata⟩ := exists_complete_closed_cap_limit_data
  refine ⟨τ, hτ, 567 * B 0, mul_nonneg (by norm_num) (hB 0), ?_⟩
  intro north
  obtain ⟨S, hS, _, _, _, _, hRm, bf, hsrc, htgt, cLow, hcLow, co,
    hbound, hcovTail, hzero, hc, hg, hpde, _⟩ := hdata north
  refine ⟨co.gInf, hzero, hc, hg, hpde, ?_⟩
  have hRicSeq (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 τ) (y : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.S3) :=
    cap_ricciNorm_bound (S j) t y (B 0)
      (hRm 0 j 0 0 (by norm_num) t ht y)
  intro t ht x
  have hconv := co.ricNorm_convergence_at (compactCapPointedMaps north S hS)
    DifferentialGeometry.Geometry.Neck.metric bf hsrc htgt 0 τ cLow hcLow hbound hcovTail ht x
  have hRic : normSq0S (co.gInf t) x 2 (metricRicci (co.gInf t) x) ≤ 81 * (B 0) ^ 2 := by
    apply le_of_tendsto hconv
    exact Filter.Eventually.of_forall (fun j => hRicSeq (co.φ j) t ht _)
  have hsqrt : Real.sqrt (normSq0S (co.gInf t) x 2 (metricRicci (co.gInf t) x)) ≤ 9 * B 0 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨mul_nonneg (by norm_num) (hB 0), by nlinarith only [hRic]⟩
  have hthree := sqrt_normSq_metricRm04_le_ricci_three (co.gInf t) x
    (by change Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3 = 3; exact finrank_euclideanSpace_fin)
  linarith only [hthree, hsqrt]

private theorem equation_through_initial (τ : ℝ) (hτ : 0 < τ)
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3)
    (hgram : ∀ (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3 => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc 0 τ ×ˢ (trivializationAt DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3 (TangentSpace (𝓡 3)) x₀).baseSet))
    (hRF : ∀ t ∈ Ioo 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) t) :
    ∀ t ∈ Ico 0 τ, ∀ (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (v w : TangentSpace (𝓡 3) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w) (Ici 0) t := by
  have hjoint := fun x₀ i j => (hgram x₀ i j).mono (_root_.Set.prod_mono Ico_subset_Icc_self subset_rfl)
  have hg (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (v w : TangentSpace (𝓡 3) x) :
      ContinuousOn (fun t => (g t).inner x v w) (Ico 0 τ) := by
    exact (tensor0SEvalCLM (I := 𝓡 3) (vec2 v w)).continuous.comp_continuousOn
      (Geometry.Metric.metricCovDeriv_contDiffOn_time g (Ico 0 τ) hjoint DifferentialGeometry.Geometry.Neck.metric 0 x).continuousOn
  have hRicField :=
    (DifferentialGeometry.Geometry.Curvature.continuousOn_ricci_riemann_scalar_of_chartGram
      g (Ico 0 τ) hjoint).1
  have hRic (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3) (v w : TangentSpace (𝓡 3) x) :
      ContinuousOn (fun t => ricciTensor (g t) x v w) (Ico 0 τ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun t : Ico 0 τ => ricciTensor (g t.val) x v w)
    have hh := hRicField.eval_continuous
      (P := Ico 0 τ) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun t => t.property) continuous_const
      (v := fun i _ => vec2 v w i) (fun _ => continuous_const)
    simpa only [metricRicciAt_apply_eq_ricciTensor] using hh
  intro t ht x v w
  by_cases ht0 : t = 0
  · subst t
    exact DifferentialGeometry.Geometry.Metric.Family.hasDerivWithinAt_metric_inner_right_of_continuousOn_of_hasDerivAt_Ioo hτ g hg hRic hRF x v w
  · exact (hRF t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ x v w).hasDerivWithinAt

theorem exists_uniform_partial_standard_solution :
    ∃ τ : ℝ, 0 < τ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ _north : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.S3,
      ∃ S : PartialStandardSolution, S.lifetime = ENNReal.ofReal τ ∧
        (∀ t ∈ Icc 0 τ, RiemannianMetricComplete (S.metric t)) ∧
        ∀ t ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.StandardInitialExistence.E3,
          Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ K := by
  obtain ⟨τ, hτ, K, hK, hlimits⟩ := exists_uniform_bounded_complete_cap_limit
  refine ⟨τ, hτ, K, hK, ?_⟩
  intro north
  obtain ⟨g, hzero, hc, hg, hpde, hRm⟩ := hlimits north
  have hdomain : (lifetimeInterval (ENNReal.ofReal τ) (ENNReal.ofReal_pos.mpr hτ)).carrier =
      Ico 0 τ := by rw [lifetimeInterval_ofReal τ hτ]; rfl
  have hregular := Geometry.Metric.Family.cartesian_contDiffOn_of_chartGram g (Icc 0 τ) hg
  let S : PartialStandardSolution :=
    { lifetime := ENNReal.ofReal τ
      lifetime_pos := ENNReal.ofReal_pos.mpr hτ
      metric := g
      smooth := by
        rw [hdomain]
        exact hregular.mono (_root_.Set.prod_mono Ico_subset_Icc_self subset_rfl)
      equation := by
        rw [hdomain]
        exact equation_through_initial τ hτ g hg hpde
      initial := hzero
      complete := by
        rw [hdomain]
        exact fun t ht => hc t (Ico_subset_Icc_self ht)
      curvature_bound := by
        intro θ hθ hθτ
        have hθτ' : θ < τ := (ENNReal.ofReal_lt_ofReal_iff hτ).mp hθτ
        exact ⟨K, hK, fun t ht x => hRm t ⟨ht.1, ht.2.trans hθτ'.le⟩ x⟩ }
  exact ⟨S, rfl, hc, hRm⟩
end DifferentialGeometry.RicciFlow
end
end

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1

theorem standard_solution_nonempty : Nonempty StandardSolution := by
  obtain ⟨τ, hτ, K, hK, hseeds⟩ := exists_uniform_partial_standard_solution
  let north : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨S, _⟩ := hseeds north
  obtain ⟨U, _⟩ := S.exists_maximal_extension
  exact ⟨U⟩

theorem standard_uniform_initial_window :
    ∃ α : ℝ, 0 < α ∧ ∃ K : ℝ, 0 < K ∧
      (∀ S : StandardSolution, ENNReal.ofReal α < S.val.lifetime) ∧
      ∀ S : StandardSolution, ∀ t ∈ Icc 0 α, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence.E3,
        Real.sqrt (normSq0S (S.val.metric t) x 4 (metricRm04 (S.val.metric t) x)) ≤ K := by
  obtain ⟨a, ha, τ, hτ, KR, hKR, hrestart⟩ := standard_uniform_closed_restart_extension
  obtain ⟨b, hb, K, hK, hcurv⟩ := standard_uniform_initial_curvature_control
  let α := min a b
  have hα : 0 < α := lt_min ha hb
  have hlife (S : StandardSolution) : ENNReal.ofReal α < S.val.lifetime := by
    by_contra hn
    have hle : S.val.lifetime ≤ ENNReal.ofReal α := le_of_not_gt hn
    have htop : S.val.lifetime ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    let T := S.val.lifetime.toReal
    have hT : 0 < T := ENNReal.toReal_pos S.val.lifetime_pos.ne' htop
    have htime : S.val.lifetime = ENNReal.ofReal T := (ENNReal.ofReal_toReal htop).symm
    have hTa : T ≤ a := by
      rw [htime] at hle
      exact ((ENNReal.ofReal_le_ofReal_iff hα.le).mp hle).trans (min_le_left a b)
    obtain ⟨G, H, Q, _, _, _, _, hext, hstrict, _, _⟩ := hrestart S.val T hT hTa htime
    exact (not_le_of_gt hstrict) (S.property Q hext).1
  refine ⟨α, hα, K, hK, hlife, ?_⟩
  intro S t ht x
  exact hcurv S.val α hα.le (min_le_right a b) (hlife S) t ht x

theorem exists_uniform_standard_lifetime : ∃ α : ℝ, IsUniformStandardLifetime α := by
  obtain ⟨α, hα, K, hK, hlife, hcurv⟩ := standard_uniform_initial_window
  refine ⟨α, hα, ?_⟩
  intro θ hθ hθα
  refine ⟨fun S => (ENNReal.ofReal_le_ofReal hθα.le).trans_lt (hlife S), K, hK.le, ?_⟩
  intro S t ht x
  exact hcurv S t ⟨ht.1, ht.2.trans hθα.le⟩ x

theorem uniformStandardLifetime_pos : 0 < uniformStandardLifetime :=
  uniformStandardLifetime_pos_iff.mpr exists_uniform_standard_lifetime

theorem standard_solution_existence :
    Nonempty StandardSolution ∧ 0 < uniformStandardLifetime :=
  ⟨standard_solution_nonempty, uniformStandardLifetime_pos⟩
end DifferentialGeometry.RicciFlow
