module

public import DifferentialGeometry.Geometry.Metric.Approximation.ProductProjectionDistortion
public import DifferentialGeometry.Geometry.Metric.Approximation.ScaledSplittingRankExclusions
public import DifferentialGeometry.Geometry.Metric.Approximation.ThinProductSplitting

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse.MetricRank

universe u v w

section KernelLevel

variable {X : Type u} [MetricSpace X] {Z : Type w} [MetricSpace Z] {p : X} {z : Z} {δ D β : ℝ}

theorem not_hasEuclideanSplitting_ge_two_of_thin_line {a : ℝ}
    (f : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) (hβ : β ≤ 3 / 20) {n : ℕ} (hn : 2 ≤ n) :
    ¬ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, v} p n β := by
  obtain ⟨π, -, h⟩ := DifferentialGeometry.Geometry.Metric.Approximation.exists_line_projection f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Rank.not_hasEuclideanSplitting_ge_two_of_line_ball hβ hε π h hn

theorem not_hasEuclideanSplitting_ge_three_of_thin_plane {a : EuclideanSpace ℝ (Fin 2)}
    (f : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) (hβ : β ≤ 3 / 20) {n : ℕ} (hn : 3 ≤ n) :
    ¬ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, v} p n β := by
  obtain ⟨π, -, h⟩ := DifferentialGeometry.Geometry.Metric.Approximation.exists_plane_projection f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.not_hasEuclideanSplitting_ge_three_of_planar_ball hβ hε π h hn

theorem not_hasEuclideanSplitting_ge_two_of_thin_halfplane {h : ℝ}
    {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) (hβ : β ≤ 3 / 20) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) {n : ℕ} (hn : 2 ≤ n) :
    ¬ DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, v} p n β := by
  obtain ⟨π, hH, hp, h'⟩ := DifferentialGeometry.Geometry.Metric.Approximation.exists_halfplane_projection f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.not_hasEuclideanSplitting_ge_two_at_halfplane_boundary hβ hε π h'
    (fun x _ => hH x) hh0 hh1 (by rw [hp]; exact ha0) (by rw [hp]; exact ha1) hn

end KernelLevel

section RankLevel

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {Z : Type w} [MetricSpace Z] {z : Z} {δ D : ℝ}

theorem scaledSplittingRank_eq_one_of_thin_line {a : ℝ}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (ℝ × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (h1 : @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  obtain ⟨π, -, h⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.exists_line_projection M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_eq_one_of_line_ball h1 hβ₂ hβ₃ hε π
    (fun x y hx hy => h x hx y hy)

theorem scaledSplittingRank_le_one_of_thin_halfplane {h : ℝ}
    {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 ({v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1} × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 1 := by
  obtain ⟨π, hH, hp, h'⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.exists_halfplane_projection M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_le_one_of_halfplane_boundary hβ₂ hβ₃ hε π
    (fun x y hx hy => h' x hx y hy) (fun x _ => hH x) hh0 hh1 (by rw [hp]; exact ha0)
    (by rw [hp]; exact ha1)

theorem scaledSplittingRank_eq_one_of_thin_halfplane {h : ℝ}
    {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 ({v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1} × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (h1 : @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  obtain ⟨π, hH, hp, h'⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.exists_halfplane_projection M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_eq_one_of_halfplane_boundary h1 hβ₂ hβ₃ hε π
    (fun x y hx hy => h' x hx y hy) (fun x _ => hH x) hh0 hh1 (by rw [hp]; exact ha0)
    (by rw [hp]; exact ha1)

theorem scaledSplittingRank_le_two_of_thin_plane {a : EuclideanSpace ℝ (Fin 2)}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100) (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p ≤ 2 := by
  obtain ⟨π, -, h⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.exists_plane_projection M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_le_two_of_planar_ball hβ₃ hε π (fun x y hx hy => h x hx y hy)

theorem scaledSplittingRank_eq_two_of_thin_plane {a : EuclideanSpace ℝ (Fin 2)}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (h2 : @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, v} ρ hρ β p = 2 := by
  obtain ⟨π, -, h⟩ := @DifferentialGeometry.Geometry.Metric.Approximation.exists_plane_projection M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact DifferentialGeometry.Geometry.Metric.Approximation.scaledSplittingRank_eq_two_of_planar_ball h2 hβ₃ hε π
    (fun x y hx hy => h x hx y hy)

end RankLevel

section RankLevel

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {Z : Type w} [MetricSpace Z] {z : Z} {δ D : ℝ}

theorem scaledSplittingRank_eq_one_of_thin_line_only {a : ℝ}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (ℝ × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 2 * δ ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one_of_thin_line f hZ hε
    (@DifferentialGeometry.Geometry.Metric.Approximation.exists_splitting_of_thin_product_line M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p δ
      (β 1) Z _ z a f hβ₁ hβ₁1) hβ₂ hβ₃

theorem scaledSplittingRank_eq_two_of_thin_plane_only {a : EuclideanSpace ℝ (Fin 2)}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₂ : 2 * δ ≤ β 2) (hβ₂1 : β 2 < 1) (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 2 :=
  scaledSplittingRank_eq_two_of_thin_plane f hZ hε
    (@DifferentialGeometry.Geometry.Metric.Approximation.exists_splitting_of_thin_product_plane M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p δ
      (β 2) Z _ z a f hβ₂ hβ₂1) hβ₃

theorem two_mul_le_of_thin (hD : 0 ≤ D) (hε : δ + D ≤ 1 / 100) {b : ℝ} (hb : 1 / 50 ≤ b) :
    2 * δ ≤ b := by
  linarith

theorem scaledSplittingRank_eq_one_of_thin_line_only_of_hundredth {a : ℝ}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (ℝ × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₁ : 1 / 50 ≤ β 1) (hβ₁1 : β 1 < 1) (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 1 :=
  scaledSplittingRank_eq_one_of_thin_line_only f hZ hε
    (two_mul_le_of_thin (le_trans dist_nonneg (hZ z z)) hε hβ₁) hβ₁1 hβ₂ hβ₃

theorem scaledSplittingRank_eq_two_of_thin_plane_only_of_hundredth
    {a : EuclideanSpace ℝ (Fin 2)}
    (f : @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₂ : 1 / 50 ≤ β 2) (hβ₂1 : β 2 < 1) (hβ₃ : β 3 ≤ 3 / 20) :
    DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata.scaledSplittingRank.{u, w} ρ hρ β p = 2 :=
  scaledSplittingRank_eq_two_of_thin_plane_only f hZ hε
    (two_mul_le_of_thin (le_trans dist_nonneg (hZ z z)) hε hβ₂) hβ₂1 hβ₃

end RankLevel

end DifferentialGeometry.Geometry.Collapse.MetricRank
