module

public import DifferentialGeometry.Geometry.Curvature.RicciRayleighOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardRayleigh
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardShiftedSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TravelingPhaseCoefficients
public import DifferentialGeometry.Geometry.Neck.RicciRayleigh

@[expose] public section

section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.StandardPositiveSeed.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.leastUpperRicciAt_initial_tip
    (S : PartialStandardSolution) :
    leastUpperRicciAt (S.metric 0) (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.StandardPositiveSeed.E3) = 1 / 2 := by
  rw [S.initial]
  exact DifferentialGeometry.Geometry.Neck.leastUpperRicciAt_zero

theorem PartialStandardSolution.exists_positive_upperRicci_seed_before
    (S : PartialStandardSolution) (t0 : ℝ)
    (ht0pos : 0 < t0) (ht0 : t0 ∈ S.domain) :
    ∃ a : ℝ, 0 < a ∧ a < t0 ∧ a ∈ S.domain ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ eta : ℝ, 0 < eta ∧
          ∀ x ∈ Metric.closedBall (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.StandardPositiveSeed.E3) r,
            eta ≤ leastUpperRicciAt (S.metric a) x := by
  have hzero : (0 : ℝ) ∈ S.domain :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos 0).mpr
      ⟨le_rfl, by simpa using S.lifetime_pos⟩
  have hc :=
    S.leastUpperRicciAt_continuousOn
      (0, (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.StandardPositiveSeed.E3)) ⟨hzero, mem_univ _⟩
  obtain ⟨delta, hdelta, hnear⟩ :=
    (Metric.continuousWithinAt_iff.mp hc)
      (1 / 4 : ℝ) (by norm_num)
  let a : ℝ := min (t0 / 2) (delta / 4)
  have ha : 0 < a := lt_min (half_pos ht0pos) (by positivity)
  have hat0 : a < t0 :=
    (min_le_left (t0 / 2) (delta / 4)).trans_lt
      (half_lt_self ht0pos)
  have hadelta : a ≤ delta / 4 :=
    min_le_right (t0 / 2) (delta / 4)
  have hquarter : delta / 4 < delta := by
    linarith only [hdelta]
  have ht0life :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t0).mp ht0
  have haD : a ∈ S.domain :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos a).mpr
      ⟨ha.le,
        (ENNReal.ofReal_le_ofReal hat0.le).trans_lt ht0life.2⟩
  refine ⟨a, ha, hat0, haD, delta / 4, by positivity,
    1 / 4, by norm_num, ?_⟩
  intro x hx
  have hdist : dist (a, x) (0, (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.StandardPositiveSeed.E3)) < delta := by
    rw [Prod.dist_eq]
    change max (dist a 0) (dist x 0) < delta
    refine max_lt_iff.mpr ⟨?_, ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_pos ha]
      exact hadelta.trans_lt hquarter
    · exact (Metric.mem_closedBall.mp hx).trans_lt hquarter
  have hclose := hnear (x := (a, x)) ⟨haD, mem_univ x⟩ hdist
  change dist (leastUpperRicciAt (S.metric a) x)
    (leastUpperRicciAt (S.metric 0) (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.StandardPositiveSeed.E3)) < (1 / 4 : ℝ) at hclose
  rw [S.leastUpperRicciAt_initial_tip, Real.dist_eq] at hclose
  have hlower := (abs_lt.mp hclose).1
  linarith only [hlower]

end DifferentialGeometry.RicciFlow
end
end

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.leastUpperRicciAt_pos
    (S : PartialStandardSolution) (t₀ : ℝ) (ht₀ : t₀ ∈ S.domain)
    (htpos : 0 < t₀) (x₀ : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3) :
    0 < leastUpperRicciAt (S.metric t₀) x₀ := by
  obtain ⟨a, ha, hat, _haD, r, hr, eta, heta, hseed⟩ :=
    S.exists_positive_upperRicci_seed_before t₀ htpos ht₀
  have hTl := ((mem_lifetimeInterval_carrier
    S.lifetime S.lifetime_pos t₀).mp ht₀).2
  let Q := S.toSolutionOn.timeShift a
  let G := DifferentialGeometry.Geometry.Metric.Family.flowG Q
  let τ : ℝ := t₀ - a
  let u : ℝ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3 → ℝ := fun s x => leastUpperRicciAt (S.metric (s + a)) x
  have hτ : 0 < τ := sub_pos.mpr hat
  obtain ⟨_hmetric, hcarrier, _hreg, C, c, hc, hphase, hgradient⟩ :=
    S.exists_traveling_phase_coefficients a t₀ ha hat hTl x₀ r hr
  have hcont : ContinuousOn (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3 => u p.1 p.2)
      (spacetimeSlab (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3) τ) := by
    have hmap : Continuous (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3 => (p.1 + a, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hm : MapsTo (fun p : ℝ × DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3 => (p.1 + a, p.2))
        (spacetimeSlab (M := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3) τ) (S.domain ×ˢ (univ : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3)) :=
      fun p hp => ⟨hcarrier p.1 hp.1, mem_univ p.2⟩
    have hh := S.leastUpperRicciAt_continuousOn.comp hmap.continuousOn hm
    exact hh
  have hnonneg : ∀ s ∈ Icc 0 τ, ∀ x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3, 0 ≤ u s x := by
    intro s hs x
    exact S.leastUpperRicciAt_nonneg (s + a) (hcarrier s hs) x
  have hinit : ∀ x ∈ Metric.closedBall (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3) r, eta ≤ u 0 x := by
    intro x hx
    simpa only [u, zero_add] using hseed x hx
  have hsupport := S.shifted_leastUpperRicci_upper_support a t₀ ha.le hat hTl
  have hpos := DifferentialGeometry.Analysis.positive_of_traveling_ball_upper_supports
    G τ hτ x₀ r eta C c hr heta hc u hcont hnonneg hsupport hinit
    (fun s hs _hspos x hx => hphase s hs x hx)
    (fun s hs _hspos x _hx => hgradient s hs x)
  simpa only [u, τ, sub_add_cancel] using hpos

theorem PartialStandardSolution.curvatureOperator_positive
    (S : PartialStandardSolution) (t : ℝ) (ht : t ∈ S.domain)
    (htpos : 0 < t) (x : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3) (n : ℕ) (c : Fin n → ℝ)
    (v w : Fin n → TangentSpace (𝓡 3) x)
    (hvw : 0 < algebraicCurvatureIdentityQuadraticEval (S.metric t) c v w) :
    0 < algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (S.metric t) x) c v w :=
  algebraicCurvatureOperatorQuadraticEval_pos_of_leastUpperRicciAt_pos
    (S.metric t) x (S.leastUpperRicciAt_pos t ht htpos x) n c v w hvw

theorem PartialStandardSolution.exists_pos_leastUpperRicciAt_tip_lower_bound
    (S : PartialStandardSolution) {T : ℝ} (hT : 0 ≤ T)
    (hTl : ENNReal.ofReal T < S.lifetime) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 T,
      c ≤ leastUpperRicciAt (S.metric t) (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3) := by
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ S.domain :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTl⟩
  have hmap : Continuous (fun t : ℝ => (t, (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3))) :=
    continuous_id.prodMk continuous_const
  have hcont : ContinuousOn
      (fun t => leastUpperRicciAt (S.metric t) (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3)) (Icc 0 T) := by
    have hh := S.leastUpperRicciAt_continuousOn.comp (f := fun t : ℝ => (t, (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveCurvature.E3)))
      (s := Icc 0 T) hmap.continuousOn (fun t ht => ⟨hdom t ht, mem_univ _⟩)
    exact hh
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hcont
  refine ⟨leastUpperRicciAt (S.metric t) 0, ?_, hmin⟩
  rcases eq_or_lt_of_le ht.1 with heq | hpos
  · subst t
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_eq S.leastUpperRicciAt_initial_tip.symm
  · exact S.leastUpperRicciAt_pos t (hdom t ht) hpos 0

end DifferentialGeometry.RicciFlow
