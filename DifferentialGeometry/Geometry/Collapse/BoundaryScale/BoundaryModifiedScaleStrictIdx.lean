module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryModifiedScaleStrict

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem boundaryCounterexampleRatio_succ_mul_le (δ₀ : ℝ) (n : ℕ) :
    boundaryCounterexampleRatio δ₀ (n + 1) * (16 * (n : ℝ) ^ 4) ≤ 1 := by
  have h := boundaryCounterexampleRatio_mul_le δ₀ (Nat.le_add_left 1 n)
  have hn4 : (n : ℝ) ^ 4 ≤ ((n + 1 : ℕ) : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) 4
  have h0 : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by positivity
  rcases le_total 0 (boundaryCounterexampleRatio δ₀ (n + 1)) with hr | hr
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn4 (by norm_num)) hr).trans h
  · exact (mul_le_mul_of_nonneg_right hr h0).trans (by simp)

theorem boundaryCounterexampleRatio_succ_le (δ₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    boundaryCounterexampleRatio δ₀ (n + 1) ≤ boundaryCounterexampleRatio δ₀ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 : 16 * (n : ℝ) ^ 4 ≤ 16 * ((n + 1 : ℕ) : ℝ) ^ 4 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg n)
      (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ)) 4
    linarith
  have hdiv : 1 / (16 * ((n + 1 : ℕ) : ℝ) ^ 4) ≤ 1 / (16 * (n : ℝ) ^ 4) :=
    one_div_le_one_div_of_le (by positivity) h4
  unfold boundaryCounterexampleRatio
  exact min_le_min_left _ (min_le_min_left _ hdiv)

theorem eventually_boundaryCounterexampleRatio_tail_succ {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {Λ w : ℝ}
    (hΛ : 0 < Λ) (hw : 0 < w) :
    ∀ᶠ n : ℕ in atTop, 3 ≤ (n : ℝ) ∧ 2 * (1 + 2 / Λ) < n ∧
      (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) ∧ 0 ≤ boundaryCounterexampleRatio δ₀ (n + 1) ∧
      boundaryCounterexampleRatio δ₀ (n + 1) * (16 * (n : ℝ) ^ 4) ≤ 1 ∧
      1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
        w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2 := by
  have htail := eventually_boundaryCounterexampleRatio_tail hδ₀ hΛ hw
  filter_upwards [htail, (tendsto_add_atTop_nat 1).eventually htail] with n hn hn1
  exact ⟨hn.1, hn.2.1, hn.2.2.1, hn1.2.2.2.1, boundaryCounterexampleRatio_succ_mul_le δ₀ n,
    hn1.2.2.2.2.2⟩

theorem eventually_thousand_mul_boundaryCounterexampleRatio_succ_sq_lt {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 < c :=
  (tendsto_add_atTop_nat 1).eventually
    (eventually_thousand_mul_boundaryCounterexampleRatio_sq_lt hδ₀ hc)

theorem eventually_exists_smooth_firstVolumeScale_strict_between_and_small_on_collar_succ :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n in atTop, ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧ (∀ p, 0 < ρ n p) ∧
              (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 < ρ n p ∧
                ρ n p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
              ∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ (i : Fin (B n).count) (p : CuspHalfSpace),
              p.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun p) < ε := by
  obtain ⟨δStar, hδStar, hS⟩ := H_smooth_scale_strict.{u}
  refine ⟨min δStar (1 / 100), lt_min hδStar (by norm_num), ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK W _ g B hcoll Λ w hΛ hw hwc
  have hw' : 0 < w / (2 * (1 + 2 / Λ) ^ 3) := by positivity
  have hδle (n : ℕ) : boundaryCounterexampleRatio δ₀ (n + 1) ≤ min δStar (1 / 100) :=
    (boundaryCounterexampleRatio_le δ₀ (n + 1)).trans hδ₀S
  have htail := eventually_boundaryCounterexampleRatio_tail_succ hδ₀ hΛ hw
  have hex : ∀ n : ℕ, ∃ ρ : (W n).Carrier → ℝ,
      (3 ≤ (n : ℝ) ∧ 2 * (1 + 2 / Λ) < n ∧ (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) ∧
        0 ≤ boundaryCounterexampleRatio δ₀ (n + 1) ∧
        boundaryCounterexampleRatio δ₀ (n + 1) * (16 * (n : ℝ) ^ 4) ≤ 1 ∧
        1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
          w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2) →
      ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ ρ ∧ (∀ p, 0 < ρ p) ∧
        (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 < ρ p ∧
          ρ p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
        ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf (g n) x y := by
    intro n
    by_cases htailn : 3 ≤ (n : ℝ) ∧ 2 * (1 + 2 / Λ) < n ∧
        (n : ℝ)⁻¹ ≤ w / (2 * (1 + 2 / Λ) ^ 3) ∧ 0 ≤ boundaryCounterexampleRatio δ₀ (n + 1) ∧
        boundaryCounterexampleRatio δ₀ (n + 1) * (16 * (n : ℝ) ^ 4) ≤ 1 ∧
        1000 * boundaryCounterexampleRatio δ₀ (n + 1) ^ 2 <
          w / (2 * (1 + 2 / Λ) ^ 3) * ((1 / 100) / (2 * (1 + 2 / Λ))) ^ 2
    · obtain ⟨h3, h2S, hnw, hδ0, hδn, hδa⟩ := htailn
      obtain ⟨ρ, hρ⟩ := hS (W n) (g n) K _ hK hδ0 ((hδle n).trans (min_le_left _ _)) (B n)
        (hcoll n) hΛ hw hwc h3 h2S hnw hδn hδa
      exact ⟨ρ, fun _ => hρ⟩
    · exact ⟨fun _ => 0, fun h => absurd h htailn⟩
  choose ρ hρ using hex
  refine ⟨ρ, ?_, fun ε hε => ?_⟩
  · filter_upwards [htail] with n hn
    exact hρ n hn
  · have hc : 0 < w / (2 * (1 + 2 / Λ) ^ 3) * min (1 / 2) (ε / 4) ^ 2 :=
      mul_pos hw' (pow_pos (lt_min (by norm_num) (by positivity)) 2)
    filter_upwards [htail, eventually_thousand_mul_boundaryCounterexampleRatio_succ_sq_lt hδ₀ hc]
      with n hn hsmall
    intro i p hp
    exact (B n).lt_of_le_two_mul_firstVolumeScale ((hδle n).trans (min_le_right _ _)) hw' hε
      hsmall (fun p => ((hρ n hn).2.2.1 p).2.le) i hp

theorem eventually_exists_smooth_firstVolumeScale_strict_between_and_normalizedCenterMetric_bounds_succ :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) →
        (∀ n, curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1))) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < euclideanThreeUnitBallVolume / 4 →
          ∃ ρ : ∀ n, (W n).Carrier → ℝ,
            (∀ᶠ n : ℕ in atTop, ∃ hρ : ∀ p, 0 < ρ n p,
              ContMDiff (W n).model 𝓘(ℝ, ℝ) ∞ (ρ n) ∧
              (∀ p, Comparison.Volume.firstVolumeScale (g n) p w / 2 < ρ n p ∧
                ρ n p < 2 * Comparison.Volume.firstVolumeScale (g n) p (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
              (∀ x y, ENNReal.ofReal |ρ n x - ρ n y| ≤
                ENNReal.ofReal Λ * riemannianEDistOf (g n) x y) ∧
              ∀ p : (W n).Carrier,
                w / (2 * (1 + 2 / Λ) ^ 3) / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤
                    (DifferentialGeometry.Geometry.Measure.ballVolume (g n) p (ρ n p)).toReal / ρ n p ^ 3 ∧
                (∀ y ∈ riemannianBallOf (normalizedCenterMetric (g n) (ρ n p) (hρ p)) p
                    ((n : ℝ) / 4),
                  Comparison.SectionalBoundedBelowAt (normalizedCenterMetric (g n) (ρ n p) (hρ p)) y
                    (-(((n : ℝ) / 4) ^ 2)⁻¹)) ∧
                (∀ R : ℝ, 0 < R → 2 * R + 2 < n → ∀ k ≤ K,
                  ∀ y ∈ riemannianBallOf (normalizedCenterMetric (g n) (ρ n p) (hρ p)) p R,
                    curvatureDerivativeNorm (normalizedCenterMetric (g n) (ρ n p) (hρ p)) k y ≤
                      (2 : ℝ) ^ (K + 2) * boundaryDerivativeConstant A K (2 * R + 2)
                        (w / (2 * (1 + 2 / Λ) ^ 3))) ∧
                (0 < distanceToBoundary (W n) (g n) p →
                  n * (distanceToBoundary (W n) (g n) p).toReal /
                      ((distanceToBoundary (W n) (g n) p).toReal + 3) <
                    (distanceToBoundary (W n) (g n) p).toReal / ρ n p) ∧
                (ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) p →
                  (n : ℝ) / 2 < (distanceToBoundary (W n) (g n) p).toReal / ρ n p ∧
                  ∀ b : ℝ, b ≤ (n : ℝ) / 2 →
                    riemannianBallOf (g n) p (b * ρ n p) ⊆
                      (W n).model.interior (W n).Carrier)) ∧
            ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (i : Fin (B n).count) (p : CuspHalfSpace),
              p.2.val 0 ≤ 96 → ρ n (((B n).collar i).toFun p) < ε := by
  obtain ⟨δH, hδH, hH⟩ := eventually_exists_smooth_firstVolumeScale_strict_between_and_small_on_collar_succ.{u}
  obtain ⟨δC, hδC, hC⟩ := clauses_of_scale.{u}
  refine ⟨min δH δC, lt_min hδH hδC, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A hA W _ g B hcoll hder Λ w hΛ hw hwc
  obtain ⟨ρ, hev, hcol⟩ := hH hδ₀ (hδ₀S.trans (min_le_left _ _)) K hK W g B hcoll hΛ hw hwc
  refine ⟨ρ, ?_, hcol⟩
  have hS : 1 < 2 * (1 + 2 / Λ) ^ 3 := by
    have h1 : 1 ≤ 1 + 2 / Λ := le_add_of_nonneg_right (by positivity)
    calc
      (1 : ℝ) < 2 * 1 := by norm_num
      _ ≤ 2 * (1 + 2 / Λ) ^ 3 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) h1) (by norm_num)
  have hw'c : w / (2 * (1 + 2 / Λ) ^ 3) < euclideanThreeUnitBallVolume := by
    exact (div_lt_self hw hS).trans
      (hwc.trans (div_lt_self CurvatureRadius.euclideanThreeUnitBallVolume_pos (by norm_num)))
  have htail := eventually_boundaryCounterexampleRatio_tail_succ hδ₀ hΛ hw
  refine (hev.and htail).mono ?_
  intro n hn
  exact ⟨hn.1.2.1, hn.1.1, hn.1.2.2.1, hn.1.2.2.2,
    hC (W n) (g n) K _ hK hn.2.2.2.2.1
      ((boundaryCounterexampleRatio_le δ₀ (n + 1)).trans (hδ₀S.trans (min_le_right _ _))) (B n)
      (hcoll n) (hder n) hA hn.2.1 hn.2.2.2.2.2.1 hn.2.2.2.1 hw'c (ρ n) hn.1.2.1
      fun p => (hn.1.2.2.1 p).2.le⟩

end DifferentialGeometry.Geometry.Collapse
