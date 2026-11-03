module

public import DifferentialGeometry.Geometry.Thurston.SphericalScrew
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

theorem exists_descend_hopfParam {M : Type*} (G : ModelCoordinates → M)
    (hper : ∀ (x : ModelCoordinates) (m : ℤ),
      G (x + fibreShift (2 * Real.pi * m)) = G x) :
    ∃ g : RoundThree → M, g ∘ hopfParam = G := by
  classical
  let g : RoundThree → M := fun u =>
    if h : ∃ x : ModelCoordinates, hopfParam x = u then G h.choose else G 0
  refine ⟨g, funext fun x => ?_⟩
  have hx : ∃ y : ModelCoordinates, hopfParam y = hopfParam x := ⟨x, rfl⟩
  dsimp [g]
  rw [dite_eq_left hx]
  obtain ⟨h0, h1, m, hm⟩ := (hopfParam_eq_hopfParam_iff hx.choose x).1 hx.choose_spec
  have hy : hx.choose = x + fibreShift (2 * Real.pi * (-m)) := by
    ext i
    fin_cases i
    · simpa [fibreShift] using h0
    · simpa [fibreShift] using h1
    · simp [fibreShift, hm]
  rw [hy]
  simpa using hper x (-m)

end DifferentialGeometry.Geometry
