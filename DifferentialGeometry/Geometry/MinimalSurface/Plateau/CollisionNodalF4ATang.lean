import DifferentialGeometry.Analysis.Elliptic.Planar.AnalyticNodalSmoothF4A
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalF4ABallify
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalF4AHeight
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionNodalF4ATransv
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexCurve2FIX2
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Collision.Arcs

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Analysis in
theorem tangent_collision_arcs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd3 : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {X : ℂ → E} {s : Set ℂ} (hs : IsOpen s)
    (hXs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ X s) (hXa : AnalyticOnNhd ℝ X s)
    (hconf : ∀ z ∈ s, DiskMapConformalAt g X z) (hharm : ∀ z ∈ s, diskMapTension g X z = 0)
    (hrank : ∀ z ∈ s, Function.Injective (fderiv ℝ X z))
    (hncX : ∀ V₁ V₂ : Set ℂ, IsOpen V₁ → IsOpen V₂ → V₁.Nonempty → Disjoint V₁ V₂ → V₁ ⊆ s →
      V₂ ⊆ s → InjOn X V₁ → InjOn X V₂ → ¬ X '' V₁ ⊆ X '' V₂)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hv : X a = X b)
    (hnot : ¬ Function.Surjective ((fderiv ℝ X a).coprod (-(fderiv ℝ X b))))
    {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ (k : ℕ) (r₂ S : ℝ) (c d : Fin (2 * k) → ℝ → ℂ) (v v' : Fin (2 * k) → ℂ),
      1 ≤ k ∧ 0 < r₂ ∧ r₂ ≤ r₁ ∧ 0 < S ∧ (∀ m, c m 0 = a) ∧ (∀ m, d m 0 = b) ∧
      (∀ m, ContDiffOn ℝ 1 (c m) (Icc 0 S)) ∧ (∀ m, InjOn (c m) (Icc 0 S)) ∧
      (∀ m, v m ≠ 0 ∧ HasDerivWithinAt (c m) (v m) (Icc 0 S) 0) ∧
      (∀ m, ContDiffOn ℝ 1 (d m) (Icc 0 S)) ∧
      (∀ m, v' m ≠ 0 ∧ HasDerivWithinAt (d m) (v' m) (Icc 0 S) 0) ∧
      (∀ m m', m ≠ m' → ¬ SameRay ℝ (v m) (v m') ∧
        ∀ s ∈ Icc 0 S, ∀ s' ∈ Icc 0 S, c m s = c m' s' → s = 0 ∧ s' = 0) ∧
      (∀ m, ∀ s ∈ Ico 0 S, X (c m s) = X (d m s)) ∧
      (∀ z' ∈ ball a r₂, ∀ w' ∈ ball b r₂, X z' = X w' →
        ∃ m, ∃ s ∈ Ico 0 S, z' = c m s ∧ w' = d m s) ∧
      (∀ z' ∈ ball a r₂, ∀ w' ∈ ball b r₂, X z' = X w' → z' ≠ a →
        Function.Surjective ((fderiv ℝ X z').coprod (-(fderiv ℝ X w')))) ∧
      (∀ m, ∀ t ∈ Icc 0 S, c m t ∈ s ∧ d m t ∈ s) ∧
      (∀ m, ContDiffOn ℝ ∞ (c m) (Icc 0 S)) := by
  have _ := hnot
  obtain ⟨k, hk, r₂, S, c, d, v, v', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16⟩ :=
    exists_collision_arcs hd3 g hs hXs hXa hconf hharm hrank hncX ha hb hab hv hr₁
  exact ⟨k, r₂, S, c, d, v, v', hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16⟩

end DifferentialGeometry.Geometry
