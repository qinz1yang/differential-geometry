module

public import DifferentialGeometry.Geometry.Curvature.RicciRayleighOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardShiftedSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.TravelingPhaseCoefficients

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev StandardPositiveCurvature.E3 := EuclideanSpace ℝ (Fin 3)

theorem PartialStandardSolution.leastUpperRicciAt_pos
    (S : PartialStandardSolution) (t₀ : ℝ) (ht₀ : t₀ ∈ S.domain)
    (htpos : 0 < t₀) (x₀ : StandardPositiveCurvature.E3) :
    0 < leastUpperRicciAt (S.metric t₀) x₀ := by
  obtain ⟨a, ha, hat, _haD, r, hr, eta, heta, hseed⟩ :=
    S.exists_positive_upperRicci_seed_before t₀ htpos ht₀
  have hTl := ((mem_lifetimeInterval_carrier
    S.lifetime S.lifetime_pos t₀).mp ht₀).2
  let Q := S.toSolutionOn.timeShift a
  let G := flowG Q
  let τ : ℝ := t₀ - a
  let u : ℝ → StandardPositiveCurvature.E3 → ℝ := fun s x => leastUpperRicciAt (S.metric (s + a)) x
  have hτ : 0 < τ := sub_pos.mpr hat
  obtain ⟨_hmetric, hcarrier, _hreg, C, c, hc, hphase, hgradient⟩ :=
    S.exists_traveling_phase_coefficients a t₀ ha hat hTl x₀ r hr
  have hcont : ContinuousOn (fun p : ℝ × StandardPositiveCurvature.E3 => u p.1 p.2)
      (spacetimeSlab (M := StandardPositiveCurvature.E3) τ) := by
    have hmap : Continuous (fun p : ℝ × StandardPositiveCurvature.E3 => (p.1 + a, p.2)) :=
      (continuous_fst.add continuous_const).prodMk continuous_snd
    have hm : MapsTo (fun p : ℝ × StandardPositiveCurvature.E3 => (p.1 + a, p.2))
        (spacetimeSlab (M := StandardPositiveCurvature.E3) τ) (S.domain ×ˢ (univ : Set StandardPositiveCurvature.E3)) :=
      fun p hp => ⟨hcarrier p.1 hp.1, mem_univ p.2⟩
    have hh := S.leastUpperRicciAt_continuousOn.comp hmap.continuousOn hm
    exact hh
  have hnonneg : ∀ s ∈ Icc 0 τ, ∀ x : StandardPositiveCurvature.E3, 0 ≤ u s x := by
    intro s hs x
    exact S.leastUpperRicciAt_nonneg (s + a) (hcarrier s hs) x
  have hinit : ∀ x ∈ Metric.closedBall (0 : StandardPositiveCurvature.E3) r, eta ≤ u 0 x := by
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
    (htpos : 0 < t) (x : StandardPositiveCurvature.E3) (n : ℕ) (c : Fin n → ℝ)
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
      c ≤ leastUpperRicciAt (S.metric t) (0 : StandardPositiveCurvature.E3) := by
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) : t ∈ S.domain :=
    (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hTl⟩
  have hmap : Continuous (fun t : ℝ => (t, (0 : StandardPositiveCurvature.E3))) :=
    continuous_id.prodMk continuous_const
  have hcont : ContinuousOn
      (fun t => leastUpperRicciAt (S.metric t) (0 : StandardPositiveCurvature.E3)) (Icc 0 T) := by
    have hh := S.leastUpperRicciAt_continuousOn.comp (f := fun t : ℝ => (t, (0 : StandardPositiveCurvature.E3)))
      (s := Icc 0 T) hmap.continuousOn (fun t ht => ⟨hdom t ht, mem_univ _⟩)
    exact hh
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hcont
  refine ⟨leastUpperRicciAt (S.metric t) 0, ?_, hmin⟩
  rcases eq_or_lt_of_le ht.1 with heq | hpos
  · subst t
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_eq S.leastUpperRicciAt_initial_tip.symm
  · exact S.leastUpperRicciAt_pos t (hdom t ht) hpos 0

end DifferentialGeometry.RicciFlow
