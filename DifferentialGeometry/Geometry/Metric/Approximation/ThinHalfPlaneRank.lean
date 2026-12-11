module

public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneNested
public import DifferentialGeometry.Geometry.Metric.Approximation.ThinProductSplitting
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneExclusion
public import DifferentialGeometry.Geometry.Metric.Approximation.ProductProjectionDistortion
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u w

local notation "HP" => {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}
local notation "HR" => {t : ℝ // 0 ≤ t}

section Splitting

variable {X : Type u} [MetricSpace X] {p : X} {δ β : ℝ} {Z : Type w} [MetricSpace Z] {z : Z}

theorem exists_splitting_of_thin_halfplane {a : HP}
    (f : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hβ : 2 * δ ≤ β) (hβ1 : β < 1) :
    SplittingRank.HasEuclideanSplitting.{u, w} p 1 β := by
  let e : HP ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin 1) × HR) :=
    halfPlaneSplitIso.trans
      (prodCongrLeft (IsometryEquiv.subRight (halfPlaneSplitIso a).fst))
  have hea : (e a).fst = 0 := sub_self (halfPlaneSplitIso a).fst
  exact exists_splitting_of_product_factor 1 e hea f hβ hβ1

end Splitting

section RankLevel

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {Z : Type w} [MetricSpace Z] {z : Z} {δ D : ℝ}

private theorem scaledSplittingRank_eq_one_local
    (h1 : @SplittingRank.HasEuclideanSplitting.{u, w} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (not_two : ¬ @SplittingRank.HasEuclideanSplitting.{u, w} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (not_three : ¬ @SplittingRank.HasEuclideanSplitting.{u, w} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 3 (β 3)) :
    SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 1 := by
  refine scaledSplittingRank_eq_iff.{u, w}.mpr ⟨by norm_num, fun _ => h1, fun j hj hj3 => ?_⟩
  obtain rfl | rfl : j = 2 ∨ j = 3 := by omega
  · exact not_two
  · exact not_three

private theorem scaledSplittingRank_eq_one_of_halfplane_boundary_local {h εm : ℝ}
    (h1 : @SplittingRank.HasEuclideanSplitting.{u, w} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hεm : εm ≤ 1 / 100)
    (π : M → EuclideanSpace ℝ (Fin 2))
    (hπ : ∀ x y : M, (ρ p)⁻¹ * dist x p < 6 → (ρ p)⁻¹ * dist y p < 6 →
      |(ρ p)⁻¹ * dist x y - ‖π x - π y‖| ≤ εm)
    (hH : ∀ x : M, (ρ p)⁻¹ * dist x p < 6 → 0 ≤ π x 1) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (hp0 : π p 0 = 0) (hp1 : π p 1 = h) :
    SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one_local h1
    (@not_hasEuclideanSplitting_ge_two_at_halfplane_boundary.{u, w} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 2) εm h hβ₂ hεm π
      (fun x hx y hy => hπ x y hx hy) (fun x hx => hH x hx) hh0 hh1 hp0 hp1 2 le_rfl)
    (@not_hasEuclideanSplitting_ge_two_at_halfplane_boundary.{u, w} M
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p (β 3) εm h hβ₃ hεm π
      (fun x hx y hy => hπ x y hx hy) (fun x hx => hH x hx) hh0 hh1 hp0 hp1 3 (by norm_num))

theorem scaledSplittingRank_eq_one_of_thin_halfplane_only {h : ℝ} {a : HP}
    (f : @KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (HP × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 2 * δ ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20) (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 1 := by
  obtain ⟨π, hH, hp, h'⟩ := @exists_halfplane_projection M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact scaledSplittingRank_eq_one_of_halfplane_boundary_local
    (show @SplittingRank.HasEuclideanSplitting.{u, w} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1) from
      @exists_splitting_of_thin_halfplane M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p δ
        (β 1) Z _ z a f hβ₁ hβ₁1)
    hβ₂ hβ₃ hε π (fun x y hx hy => h' x hx y hy) (fun x _ => hH x) hh0 hh1
    (by rw [hp]; exact ha0) (by rw [hp]; exact ha1)

theorem scaledSplittingRank_eq_one_of_thin_halfplane_only_of_hundredth {h : ℝ} {a : HP}
    (f : @KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (HP × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 1 / 50 ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20) (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 1 := by
  have hD : 0 ≤ D := le_trans dist_nonneg (hZ z z)
  have h2δ : 2 * δ ≤ β 1 := by linarith only [hε, hD, hβ₁]
  exact scaledSplittingRank_eq_one_of_thin_halfplane_only f hZ hε h2δ hβ₁1 hβ₂ hβ₃
    hh0 hh1 ha0 ha1

end RankLevel

end DifferentialGeometry.Geometry.Metric.Approximation
