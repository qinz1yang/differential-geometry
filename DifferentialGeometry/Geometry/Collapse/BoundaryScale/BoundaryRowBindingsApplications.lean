module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.BoundaryRowBindings

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem curvatureRadius_mem_Icc_one_thirteen_of_distanceToBoundary_le_ten :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ →
      δ ≤ δStar → NearlyCuspidalBoundary W g K δ → ∀ p,
        distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
          1 ≤ curvatureRadius g p ∧ curvatureRadius g p ≤ ENNReal.ofReal 13 := by
  obtain ⟨δS, hδS, h1⟩ := collar_pinching_and_volume_bounds.{u}
  refine ⟨δS, hδS, ?_⟩
  intro W hW g K δ hK hδ0 hδ B p hp
  obtain ⟨-, -, hball, hloc, hc, -, -⟩ := h1 W g K δ hK hδ0 hδ B
  obtain ⟨i, x, z₁, hz0, hz11, hpx⟩ := hloc p hp
  have hz : (x, halfSpaceOneLift z₁).2.val 0 ≤ 96 := by
    change max z₁ 0 ≤ 96
    exact max_le (by linarith) (by norm_num)
  have hR1 := (hball i (x, halfSpaceOneLift z₁) hz).2.2.1
  rw [hpx] at hR1
  refine ⟨hR1, ((hc hW p).2).trans ?_⟩
  calc distanceToBoundary W g p + ENNReal.ofReal 3
      ≤ ENNReal.ofReal 10 + ENNReal.ofReal 3 := add_le_add hp le_rfl
    _ = ENNReal.ofReal 13 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num

theorem eventually_two_mul_firstVolumeScale_lt_curvatureRadius :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ)
      (W : ℕ → CompactCarrier.{u}) (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
      (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
      (∀ n, Riemannian.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
      ∀ᶠ n : ℕ in atTop, ∀ p : (W n).Carrier,
        ENNReal.ofReal (2 * n * firstVolumeScale (g n) p (n : ℝ)⁻¹) <
          curvatureRadius (g n) p := by
  obtain ⟨δS, hδS, h4⟩ := row_counterexample.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A W g B hcoll hder
  filter_upwards [eventually_ge_atTop 3] with n hn p
  exact (h4 hδ₀ hδ₀S K hK A W g B hcoll hder n hn p).1

theorem eventually_scaled_ball_subset_interior_of_distanceToBoundary_gt_ten :
    ∃ δStar > 0, ∀ {δ₀ : ℝ}, 0 < δ₀ → δ₀ ≤ δStar → ∀ (K : ℕ), 2 ≤ K → ∀ (A : ℝ → ℝ),
      (∀ w, 0 < w → w < Riemannian.euclideanThreeUnitBallVolume → 0 < A w) →
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier),
        (∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ n)) →
        (∀ n, Riemannian.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ n)) →
        ∀ {Λ w : ℝ}, 0 < Λ → 0 < w → w < Riemannian.euclideanThreeUnitBallVolume / 4 → ∀ b : ℝ,
          ∃ ρ : ∀ n, (W n).Carrier → ℝ, ∀ᶠ n : ℕ in atTop, (∀ p, 0 < ρ n p) ∧
            ∀ p : (W n).Carrier, ENNReal.ofReal 10 < distanceToBoundary (W n) (g n) p →
              riemannianBallOf (g n) p (b * ρ n p) ⊆ (W n).model.interior (W n).Carrier := by
  obtain ⟨δS, hδS, h6⟩ := row_eventually.{u}
  refine ⟨δS, hδS, ?_⟩
  intro δ₀ hδ₀ hδ₀S K hK A hA W _ g B hcoll hder Λ w hΛ hw hwc b
  obtain ⟨ρ, hev, -⟩ := h6 hδ₀ hδ₀S K hK A hA W g B hcoll hder hΛ hw hwc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * b)
  refine ⟨ρ, (hev.and (eventually_ge_atTop N)).mono ?_⟩
  intro n hn
  obtain ⟨hρn, -, -, -, hD⟩ := hn.1
  refine ⟨hρn, fun p hp => ((hD p).2.2.2.2 hp).2 b ?_⟩
  have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn.2
  linarith only [hN, hn']

theorem zeroBall_radius_lt_hundredth :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → ∀ B : NearlyCuspidalBoundary W g K δ,
      boundaryVolumeCollapsed W g δ →
      ∀ {n w' : ℝ}, 3 ≤ n → δ * (16 * n ^ 4) ≤ 1 → n⁻¹ ≤ w' →
      ∀ ρ : W.Carrier → ℝ, (∀ p, 0 < ρ p) → (∀ p, ρ p ≤ 2 * firstVolumeScale g p w') →
      ∀ (i : Fin B.count) (q : CuspHalfSpace), q.2.val 0 ≤ 98 →
      ∀ (z : W.Carrier) {R₀ V : ℝ}, 0 ≤ V → 300 * V < n →
        (B.collar i).toFun q ∈ riemannianBallOf g z R₀ → R₀ ≤ V * ρ z → R₀ < 1 / 100 := by
  obtain ⟨δS, hδS, h5⟩ := zeroBall_bounds_of_scale.{u}
  refine ⟨δS, hδS, ?_⟩
  intro W g K δ hK hδ0 hδ B hcoll n w' hn hδn hwn ρ hρ hρu i q hq z R₀ V hV hVn hx hR₀
  have hnpos : 0 < n := by linarith
  have hVn' : V < n := by linarith
  have h := (h5 W g K δ hK hδ0 hδ B hcoll hn hδn hwn ρ hρ hρu i q hq z hx hR₀ hVn').2.2
  have h3 : 3 * V / n ≤ 1 / 100 := by
    rw [div_le_iff₀ hnpos]
    linarith
  linarith

end DifferentialGeometry.Geometry.Collapse
