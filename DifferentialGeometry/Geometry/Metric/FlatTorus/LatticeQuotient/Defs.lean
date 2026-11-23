module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Net

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

structure LatticePeriods where
  L : Fin 3 → ℝ
  pos : ∀ i, 0 < L i

def TorusGroup (_Λ : LatticePeriods) : Type := Multiplicative (Fin 3 → ℤ)

instance (Λ : LatticePeriods) : Group (TorusGroup Λ) :=
  inferInstanceAs (Group (Multiplicative (Fin 3 → ℤ)))

def TorusGroup.toInts {Λ : LatticePeriods} (n : TorusGroup Λ) : Fin 3 → ℤ :=
  Multiplicative.toAdd (α := Fin 3 → ℤ) n

def TorusGroup.ofInts (Λ : LatticePeriods) (m : Fin 3 → ℤ) : TorusGroup Λ :=
  Multiplicative.ofAdd (α := Fin 3 → ℤ) m

theorem toInts_one (Λ : LatticePeriods) : (1 : TorusGroup Λ).toInts = 0 := rfl

theorem toInts_mul {Λ : LatticePeriods} (a b : TorusGroup Λ) :
    (a * b).toInts = a.toInts + b.toInts := rfl

namespace LatticePeriods

def latticeVec (Λ : LatticePeriods) (n : TorusGroup Λ) : E3 :=
  WithLp.toLp 2 fun i => ((n.toInts i : ℤ) : ℝ) * Λ.L i

private theorem latticeVec_eq_general (Λ : LatticePeriods) (n : TorusGroup Λ) :
    latticeVec Λ n = DifferentialGeometry.FlatTorus.latticeVec Λ.L n.toInts := rfl

theorem latticeVec_apply (Λ : LatticePeriods) (n : TorusGroup Λ) (i : Fin 3) :
    latticeVec Λ n i = ((n.toInts i : ℤ) : ℝ) * Λ.L i := by
  simpa only [latticeVec_eq_general] using
    DifferentialGeometry.FlatTorus.latticeVec_apply Λ.L n.toInts i

theorem latticeVec_one (Λ : LatticePeriods) : latticeVec Λ 1 = 0 := by
  ext i
  simp [latticeVec_apply, toInts_one]

theorem latticeVec_mul (Λ : LatticePeriods) (a b : TorusGroup Λ) :
    latticeVec Λ (a * b) = latticeVec Λ a + latticeVec Λ b := by
  ext i
  simp [latticeVec_apply, toInts_mul, add_mul]

end LatticePeriods

instance (Λ : LatticePeriods) : MulAction (TorusGroup Λ) E3 where
  smul n x := x + LatticePeriods.latticeVec Λ n
  one_smul x := by
    change x + LatticePeriods.latticeVec Λ 1 = x
    rw [LatticePeriods.latticeVec_one, add_zero]
  mul_smul a b x := by
    change x + LatticePeriods.latticeVec Λ (a * b) = (x + LatticePeriods.latticeVec Λ b) + LatticePeriods.latticeVec Λ a
    rw [LatticePeriods.latticeVec_mul]
    abel

abbrev Tor (Λ : LatticePeriods) : Type :=
  MulAction.orbitRel.Quotient (TorusGroup Λ) E3

def torPi (Λ : LatticePeriods) : E3 → Tor Λ := Quotient.mk''

end DifferentialGeometry.FlatTorus
