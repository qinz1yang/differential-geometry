import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalBiLipschitz
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Collision.Arcs

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem exists_injOn_ball_of_injective_fderiv {X : ℂ → E} {z : ℂ}
    (hX : ContDiffAt ℝ 1 X z) (hD : Function.Injective (fderiv ℝ X z)) :
    ∃ r > 0, InjOn X (ball z r) := by
  have hstrict : HasStrictFDerivAt X (fderiv ℝ X z) z :=
    hX.hasStrictFDerivAt (by norm_num)
  obtain ⟨U, hU, hinj⟩ :=
    DifferentialGeometry.Analysis.HasStrictFDerivAt.locallyInjOn hstrict hD
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  exact ⟨r, hr, hinj.mono hball⟩

theorem transverse_collision_arcs (hd3 : Module.finrank ℝ E = 3)
    {X : ℂ → E} {s : Set ℂ} (hs : IsOpen s) (hX : ContDiffOn ℝ ∞ X s)
    {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hv : X a = X b)
    (hDa : Function.Injective (fderiv ℝ X a)) (hDb : Function.Injective (fderiv ℝ X b))
    (htr : Function.Surjective ((fderiv ℝ X a).coprod (-(fderiv ℝ X b))))
    {r₁ : ℝ} (hr₁ : 0 < r₁) :
∃ (r₂ S : ℝ) (c d : Fin (2 * 1) → ℝ → ℂ) (v v' : Fin (2 * 1) → ℂ),
      0 < r₂ ∧ r₂ ≤ r₁ ∧ 0 < S ∧ (∀ m, c m 0 = a) ∧ (∀ m, d m 0 = b) ∧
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
      (∀ m, ContDiffOn ℝ ∞ (c m) (Icc 0 S)) :=
  exists_collision_arcs_of_surjective hd3 hs hX ha hb hv hDa hDb htr hr₁

end DifferentialGeometry.Geometry
