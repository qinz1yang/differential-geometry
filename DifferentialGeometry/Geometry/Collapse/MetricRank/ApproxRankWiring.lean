import DifferentialGeometry.Geometry.Collapse.MetricRank.ApproxDistortion
import DifferentialGeometry.Geometry.Collapse.MetricRank.RankAdaptersBinding

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

universe u v w

section KernelLevel

variable {X : Type u} [MetricSpace X] {Z : Type w} [MetricSpace Z] {p : X} {z : Z} {δ D β : ℝ}

theorem not_hasEuclideanSplitting_ge_two_of_thin_line_SMR {a : ℝ}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) (hβ : β ≤ 3 / 20) {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasEuclideanSplitting.{u, v} p n β := by
  obtain ⟨π, -, h⟩ := exists_line_projection_SMR f hZ hε
  exact not_hasEuclideanSplitting_ge_two_of_line_ball_SMR hβ hε π h hn

theorem not_hasEuclideanSplitting_ge_three_of_thin_plane_SMR {a : EuclideanSpace ℝ (Fin 2)}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) (hβ : β ≤ 3 / 20) {n : ℕ} (hn : 3 ≤ n) :
    ¬ HasEuclideanSplitting.{u, v} p n β := by
  obtain ⟨π, -, h⟩ := exists_plane_projection_SMR f hZ hε
  exact not_hasEuclideanSplitting_ge_three_of_planar_ball_SMR hβ hε π h hn

theorem not_hasEuclideanSplitting_ge_two_of_thin_halfplane_SMR {h : ℝ}
    {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ) (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D)
    (hε : δ + D ≤ 1 / 100) (hβ : β ≤ 3 / 20) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasEuclideanSplitting.{u, v} p n β := by
  obtain ⟨π, hH, hp, h'⟩ := exists_halfplane_projection_SMR f hZ hε
  exact not_hasEuclideanSplitting_ge_two_at_halfplane_boundary_SMR hβ hε π h'
    (fun x _ => hH x) hh0 hh1 (by rw [hp]; exact ha0) (by rw [hp]; exact ha1) hn

end KernelLevel

section RankLevel

variable {M : Type u} [m : MetricSpace M] {ρ : M → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {p : M}
  {Z : Type w} [MetricSpace Z] {z : Z} {δ D : ℝ}

theorem scaledSplittingRank_eq_one_of_thin_line_SMR {a : ℝ}
    (f : @KleinerLottApprox M (WithLp 2 (ℝ × Z)) (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p
      (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (h1 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  obtain ⟨π, -, h⟩ := @exists_line_projection_SMR M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact scaledSplittingRank_eq_one_of_line_ball_SMR h1 hβ₂ hβ₃ hε π
    (fun x y hx hy => h x hx y hy)

theorem scaledSplittingRank_le_one_of_thin_halfplane_SMR {h : ℝ}
    {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : @KleinerLottApprox M (WithLp 2 ({v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1} × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    scaledSplittingRank.{u, v} ρ hρ β p ≤ 1 := by
  obtain ⟨π, hH, hp, h'⟩ := @exists_halfplane_projection_SMR M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact scaledSplittingRank_le_one_of_halfplane_boundary_SMR hβ₂ hβ₃ hε π
    (fun x y hx hy => h' x hx y hy) (fun x _ => hH x) hh0 hh1 (by rw [hp]; exact ha0)
    (by rw [hp]; exact ha1)

theorem scaledSplittingRank_eq_one_of_thin_halfplane_SMR {h : ℝ}
    {a : {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}}
    (f : @KleinerLottApprox M (WithLp 2 ({v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1} × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (h1 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 1 (β 1))
    (hβ₂ : β 2 ≤ 3 / 20) (hβ₃ : β 3 ≤ 3 / 20) (hh0 : 0 ≤ h) (hh1 : h ≤ 1 / 20)
    (ha0 : a.1 0 = 0) (ha1 : a.1 1 = h) :
    scaledSplittingRank.{u, v} ρ hρ β p = 1 := by
  obtain ⟨π, hH, hp, h'⟩ := @exists_halfplane_projection_SMR M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact scaledSplittingRank_eq_one_of_halfplane_boundary_SMR h1 hβ₂ hβ₃ hε π
    (fun x y hx hy => h' x hx y hy) (fun x _ => hH x) hh0 hh1 (by rw [hp]; exact ha0)
    (by rw [hp]; exact ha1)

theorem scaledSplittingRank_le_two_of_thin_plane_SMR {a : EuclideanSpace ℝ (Fin 2)}
    (f : @KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100) (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, v} ρ hρ β p ≤ 2 := by
  obtain ⟨π, -, h⟩ := @exists_plane_projection_SMR M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact scaledSplittingRank_le_two_of_planar_ball_SMR hβ₃ hε π (fun x y hx hy => h x hx y hy)

theorem scaledSplittingRank_eq_two_of_thin_plane_SMR {a : EuclideanSpace ℝ (Fin 2)}
    (f : @KleinerLottApprox M (WithLp 2 (EuclideanSpace ℝ (Fin 2) × Z))
      (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) _ p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) (hε : δ + D ≤ 1 / 100)
    (h2 : @HasEuclideanSplitting.{u, v} M (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) p 2 (β 2))
    (hβ₃ : β 3 ≤ 3 / 20) :
    scaledSplittingRank.{u, v} ρ hρ β p = 2 := by
  obtain ⟨π, -, h⟩ := @exists_plane_projection_SMR M
    (m.rescale (ρ p)⁻¹ (inv_pos.mpr (hρ p))) Z _ p z δ D a f hZ hε
  exact scaledSplittingRank_eq_two_of_planar_ball_SMR h2 hβ₃ hε π
    (fun x y hx hy => h x hx y hy)

end RankLevel

end DifferentialGeometry.MetricGeometry
