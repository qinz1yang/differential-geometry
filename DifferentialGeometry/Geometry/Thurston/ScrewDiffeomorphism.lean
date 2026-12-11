module

public import DifferentialGeometry.Geometry.Thurston.Models.ConeModelSolidTorus
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Geometry.Thurston.Models.ConeModel
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension
public import Mathlib.RingTheory.SimpleRing.Principal
public import DifferentialGeometry.Topology.ThreeManifold.SolidTorus.MonodromyQuotient
public import DifferentialGeometry.Topology.Algebra.Group.Bezout
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

def screwDiffeomorph (θ s : ℝ) :
    ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  MulAction.smulDiffeomorph (n := ∞) (𝓡 3) (⟨1⟩ : ScrewGroup θ s)

theorem screwDiffeomorph_apply (θ s : ℝ) (x : ModelCoordinates) :
    screwDiffeomorph θ s x = planeRotation θ x + fibreShift s := by
  change planeRotation (θ * ((1 : ℤ) : ℝ)) x + fibreShift (s * ((1 : ℤ) : ℝ)) = _
  simp only [Int.cast_one, mul_one]

def fibreTranslation (s : ℝ) :
    ModelCoordinates ≃ₘ⟮𝓡 3, 𝓡 3⟯ ModelCoordinates :=
  screwDiffeomorph 0 s

theorem fibreTranslation_apply (s : ℝ) (x : ModelCoordinates) :
    fibreTranslation s x = x + fibreShift s := by
  rw [fibreTranslation, screwDiffeomorph_apply]
  congr 1
  ext i
  fin_cases i <;> simp

end DifferentialGeometry.Geometry
