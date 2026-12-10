module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

noncomputable section
open Multiplicative
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling

abbrev torusBase : Torus := (1, 1)

def torusCoordinates : FundamentalGroup Torus torusBase ≃* Multiplicative (Fin 2 → ℤ) :=
  DifferentialGeometry.Topology.torusFundamentalGroup.trans ((MulEquiv.prodMultiplicative ℤ ℤ).symm.trans
    (AddEquiv.toMultiplicative (LinearEquiv.finTwoArrow ℤ ℤ).toAddEquiv.symm))

theorem torus_mul_comm (a b : FundamentalGroup Torus torusBase) : a * b = b * a :=
  torusCoordinates.injective (by rw [map_mul, map_mul, mul_comm])

theorem markedMap_torus_eq (f : C(Torus, Torus)) (γ γ' : Path torusBase (f torusBase)) :
    DifferentialGeometry.Topology.markedMap f torusBase γ = DifferentialGeometry.Topology.markedMap f torusBase γ' := by
  ext g
  simp only [DifferentialGeometry.Topology.markedMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [fundamentalGroupChangeBasepoint_connector γ γ', MulAut.conj_apply, torus_mul_comm _ _,
    inv_mul_cancel_left]

def torusAut (f : C(Torus, Torus)) :
    FundamentalGroup Torus torusBase →* FundamentalGroup Torus torusBase :=
  DifferentialGeometry.Topology.markedMap f torusBase (PathConnectedSpace.somePath _ _)

theorem torusAut_eq (f : C(Torus, Torus)) (γ : Path torusBase (f torusBase)) :
    torusAut f = DifferentialGeometry.Topology.markedMap f torusBase γ :=
  markedMap_torus_eq f _ γ

def coordinateLinear (h : FundamentalGroup Torus torusBase →* FundamentalGroup Torus torusBase) :
    (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  (AddMonoidHom.toMultiplicative.symm
    ((torusCoordinates.toMonoidHom.comp h).comp torusCoordinates.symm.toMonoidHom)).toIntLinearMap

def torusMapMatrix (f : C(Torus, Torus)) : Matrix (Fin 2) (Fin 2) ℤ :=
  LinearMap.toMatrix' (coordinateLinear (torusAut f))

def torusMatrix (φ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  torusMapMatrix ⟨φ, φ.continuous⟩

def IsPrimitive (v : ℤ × ℤ) : Prop := Int.gcd v.1 v.2 = 1

def slopeSetoid : Setoid {v : ℤ × ℤ // IsPrimitive v} where
  r v w := w.1 = v.1 ∨ w.1 = -v.1
  iseqv := ⟨fun _ => Or.inl rfl, by rintro v w (h | h) <;> simp [h], by
    rintro u v w (h | h) (h' | h') <;> simp [h, h']⟩

def PrimitiveSlope : Type := Quotient slopeSetoid

def smulVec (A : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)

namespace PrimitiveSlope

def mk (v : ℤ × ℤ) (hv : IsPrimitive v) : PrimitiveSlope := Quotient.mk slopeSetoid ⟨v, hv⟩

end PrimitiveSlope

def primitiveFillingCorrection
    (φ φ' ψ : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus) :
    Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus :=
  (φ.trans ψ).trans φ'.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.DehnFilling
