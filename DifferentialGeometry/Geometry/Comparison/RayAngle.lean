module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem comparisonAngle_self_dist_eq_zero_iff {X : Type*} [MetricSpace X] {s : ℝ} (hs : 0 < s)
    (x y : X) : comparisonAngle s s (dist x y) = 0 ↔ x = y := by
  rw [comparisonAngle, comparisonCosine, Real.arccos_eq_zero]
  have hden : 0 < 2 * s * s := by positivity
  rw [le_div_iff₀ hden]
  constructor
  · intro h
    have hd : dist x y = 0 := by
      nlinarith [sq_nonneg (dist x y), dist_nonneg (x := x) (y := y)]
    exact dist_eq_zero.mp hd
  · intro h
    rw [h, dist_self]
    nlinarith

end DifferentialGeometry.Geometry.Comparison.Toponogov

namespace DifferentialGeometry.Geometry.Comparison.EndAngles

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Comparison.Toponogov

variable {W : Type*} [MetricSpace W] {E : UniformSpace.Completion W}

theorem comparisonAngle_le_angle_near_endpoint (a b : Geometry.EndRay E) {θ : ℝ}
    (hlimit : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
      ∀ s ∈ Ioc 0 d, ∀ t ∈ Ioc 0 d,
        |comparisonAngle s t (dist (a.point s) (b.point t)) - θ| < η)
    (hmono : ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
      ∀ s s' t t', 0 < s → s ≤ s' → s' ≤ d → 0 < t → t ≤ t' → t' ≤ d →
        comparisonAngle s' t' (dist (a.point s') (b.point t')) ≤
          comparisonAngle s t (dist (a.point s) (b.point t))) :
    ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
      ∀ s ∈ Ioc 0 d, ∀ t ∈ Ioc 0 d,
        comparisonAngle s t (dist (a.point s) (b.point t)) ≤ θ := by
  obtain ⟨d, hd, hlen, hmono⟩ := hmono
  refine ⟨d, hd, hlen, ?_⟩
  intro s hs t ht
  by_contra hnot
  have hgap : 0 < (comparisonAngle s t (dist (a.point s) (b.point t)) - θ) / 2 := by
    linarith [lt_of_not_ge hnot]
  obtain ⟨e, he, -, hlim⟩ := hlimit _ hgap
  let q := min e (min s t)
  have hq : 0 < q := lt_min he (lt_min hs.1 ht.1)
  have hqe : q ≤ e := min_le_left _ _
  have hqs : q ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hqt : q ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hcmp := hmono q s q t hq hqs hs.2 hq hqt ht.2
  have hclose := (abs_lt.mp (hlim q ⟨hq, hqe⟩ q ⟨hq, hqe⟩)).2
  linarith

theorem angle_eq_zero_iff_eventuallyEqual (a b : Geometry.EndRay E) {θ : ℝ}
    (hlimit : ∀ η : ℝ, 0 < η → ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
      ∀ s ∈ Ioc 0 d, ∀ t ∈ Ioc 0 d,
        |comparisonAngle s t (dist (a.point s) (b.point t)) - θ| < η)
    (hmono : ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
      ∀ s s' t t', 0 < s → s ≤ s' → s' ≤ d → 0 < t → t ≤ t' → t' ≤ d →
        comparisonAngle s' t' (dist (a.point s') (b.point t')) ≤
          comparisonAngle s t (dist (a.point s) (b.point t))) :
    θ = 0 ↔ a.EventuallyEqual b := by
  constructor
  · intro hzero
    obtain ⟨d, hd, hlen, hcmp⟩ := comparisonAngle_le_angle_near_endpoint a b hlimit hmono
    refine ⟨d, hd, hlen, fun s hs => ?_⟩
    apply (comparisonAngle_self_dist_eq_zero_iff hs.1 (a.point s) (b.point s)).mp
    apply le_antisymm
    · simpa only [hzero] using hcmp s hs s hs
    · exact (comparisonAngle_mem_Icc _ _ _).1
  · rintro ⟨e, he, -, heq⟩
    have hsmall : ∀ η : ℝ, 0 < η → |θ| < η := by
      intro η hη
      obtain ⟨d, hd, -, hlim⟩ := hlimit η hη
      have hs : min d e ∈ Ioc 0 d := ⟨lt_min hd he, min_le_left _ _⟩
      have hzero : comparisonAngle (min d e) (min d e)
          (dist (a.point (min d e)) (b.point (min d e))) = 0 :=
        (comparisonAngle_self_dist_eq_zero_iff hs.1 _ _).mpr
          (heq _ ⟨lt_min hd he, min_le_right _ _⟩)
      simpa only [hzero, zero_sub, abs_neg] using hlim _ hs _ hs
    by_contra hne
    exact lt_irrefl _ (hsmall |θ| (abs_pos.mpr hne))

end DifferentialGeometry.Geometry.Comparison.EndAngles
