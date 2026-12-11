module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Geometry.Euclidean.EuclidShapeFold
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Set
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

inductive CompactCurvature
  | hyperbolic
  | flat
  | spherical
  deriving DecidableEq

namespace CompactCurvature

def eps : CompactCurvature → ℝ
  | hyperbolic => 1
  | flat => 0
  | spherical => -1

end CompactCurvature

def compactProfileSlope : ℝ := 2 / 5

def basePlusSeven : Set ℂ := {u | ‖u‖ < 7 / 2 ∧ 0 ≤ u.im}

structure CompactShape where
  curv : CompactCurvature
  p₁ : ℕ
  p₂ : ℕ
  p₃ : ℕ
  two_le_p₁ : 2 ≤ p₁
  two_le_p₂ : 2 ≤ p₂
  two_le_p₃ : 2 ≤ p₃
  angle_cond : (curv = .hyperbolic ∧ (1 / p₁ + 1 / p₂ + 1 / p₃ : ℝ) < 1) ∨
    (curv = .flat ∧ (1 / p₁ + 1 / p₂ + 1 / p₃ : ℝ) = 1) ∨
    (curv = .spherical ∧ 1 < (1 / p₁ + 1 / p₂ + 1 / p₃ : ℝ))

namespace CompactShape

variable (σ : CompactShape)

def eps : ℝ := σ.curv.eps

def θ₁ : ℝ := Real.pi / σ.p₁

def θ₂ : ℝ := Real.pi / σ.p₂

def θ₃ : ℝ := Real.pi / σ.p₃

def sideCos (a b c : ℝ) : ℝ := (Real.cos c + Real.cos a * Real.cos b) / (Real.sin a * Real.sin b)

def sideTan (a b c : ℝ) : ℝ :=
  match σ.curv with
  | .hyperbolic => Real.sqrt ((sideCos a b c - 1) / (sideCos a b c + 1))
  | .flat => Real.sin c
  | .spherical => Real.sqrt ((1 - sideCos a b c) / (1 + sideCos a b c))

def vertexOne : ℂ := (σ.sideTan σ.θ₁ σ.θ₃ σ.θ₂ : ℂ) * exp (σ.θ₃ * I)

def vertexTwo : ℂ := (σ.sideTan σ.θ₂ σ.θ₃ σ.θ₁ : ℂ)

def plane : Set ℂ := {z | σ.eps * ‖z‖ ^ 2 < 1}

def disc (v z : ℂ) : ℂ := (z - v) / (1 - σ.eps * conj v * z)

def discInv (v w : ℂ) : ℂ := (w + v) / (1 + σ.eps * conj v * w)

def apexDisc (v : ℂ) (r : ℝ) : Set ℂ := {z | 1 - σ.eps * conj v * z ≠ 0 ∧ ‖σ.disc v z‖ < r}

def rotOne (z : ℂ) : ℂ := -(exp (-((σ.θ₃ : ℂ) * I)) * σ.disc σ.vertexOne z)

def rotTwo (z : ℂ) : ℂ := -(exp ((σ.θ₂ : ℂ) * I) * σ.disc σ.vertexTwo z)

def wallSide : Fin 3 → ℂ → ℝ
  | 0 => fun z => z.im
  | 1 => fun z => (exp ((σ.θ₃ : ℂ) * I) * conj z).im
  | 2 => fun z => (-(exp ((σ.θ₂ : ℂ) * I) * ((z - σ.vertexTwo) *
      conj (1 - σ.eps * conj σ.vertexTwo * z)))).im

def triangle : Set ℂ := {z | z ∈ σ.plane ∧ ∀ i, 0 ≤ σ.wallSide i z}

def foldWall (i : Fin 3) : Set ℂ := {z | z ∈ σ.triangle ∧ σ.wallSide i z = 0}

def reflTwoAux (z : ℂ) : ℂ := exp (-(2 * (σ.θ₂ : ℂ) * I)) * conj (σ.disc σ.vertexTwo z)

protected def refl : Fin 3 → ℂ → ℂ
  | 0 => fun z => conj z
  | 1 => fun z => exp (2 * (σ.θ₃ : ℂ) * I) * conj z
  | 2 => fun z => σ.discInv σ.vertexTwo (σ.reflTwoAux z)

def reflChart : Fin 3 → Set ℂ
  | 0 => univ
  | 1 => univ
  | 2 => {z | 1 - σ.eps * conj σ.vertexTwo * z ≠ 0 ∧
      1 + σ.eps * conj σ.vertexTwo * σ.reflTwoAux z ≠ 0}

def pairThree (z : ℂ) : ℂ := σ.refl 0 (σ.refl 1 z)

def pairOne (z : ℂ) : ℂ := σ.refl 1 (σ.refl 2 z)

def pairTwo (z : ℂ) : ℂ := σ.refl 2 (σ.refl 0 z)

def doubleDomain : Set ℂ := (σ.triangle ∪ σ.refl 0 '' σ.triangle) \ {0}

def doubleFold (f : ℂ → ℂ) (z : ℂ) : ℂ := if 0 ≤ z.im then f z else conj (f (conj z))

structure FoldData where
  U : Set ℂ
  f : ℂ → ℂ
  isOpen_U : IsOpen U
  U_subset_plane : U ⊆ σ.plane
  zero_not_mem_U : (0 : ℂ) ∉ U
  triangle_diff_subset_U : σ.triangle \ {0} ⊆ U
  contDiffOn_f : ContDiffOn ℝ ∞ f U
  det_fderiv_pos : ∀ z ∈ U, z ≠ σ.vertexOne → z ≠ σ.vertexTwo → 0 < (fderiv ℝ f z).det
  V : Fin 3 → Set ℂ
  isOpen_V : ∀ i, IsOpen (V i)
  V_subset_U : ∀ i, V i ⊆ U
  V_subset_reflChart : ∀ i, V i ⊆ σ.reflChart i
  foldWall_diff_subset_V : ∀ i, σ.foldWall i \ {0} ⊆ V i
  refl_mapsTo_V : ∀ i, MapsTo (σ.refl i) (V i) (V i)
  f_refl : ∀ i, ∀ z ∈ V i, f (σ.refl i z) = conj (f z)
  bijOn_f : BijOn f (σ.triangle \ {0}) basePlusSeven
  apexRadius : Fin 3 → ℝ
  apexRadius_pos : ∀ i, 0 < apexRadius i
  f_apexOne : ∀ z ∈ σ.apexDisc σ.vertexOne (apexRadius 0),
    z ∈ U ∧ f z = 3 / 2 + σ.rotOne z ^ σ.p₁ / 2
  f_apexTwo : ∀ z ∈ σ.apexDisc σ.vertexTwo (apexRadius 1),
    z ∈ U ∧ f z = -(3 / 2) + σ.rotTwo z ^ σ.p₂ / 2
  f_outer : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < apexRadius 2 → z ∈ U ∧ f z = DifferentialGeometry.Geometry.Euclidean.compactOuterGerm σ.p₃ z

theorem wallSide_two_eq (z : ℂ) : σ.wallSide 2 z =
    (σ.rotTwo z).im * Complex.normSq (1 - σ.eps * conj σ.vertexTwo * z) := by
  change (-(exp ((σ.θ₂ : ℂ) * I) * ((z - σ.vertexTwo) *
    conj (1 - σ.eps * conj σ.vertexTwo * z)))).im = _
  set D := 1 - σ.eps * conj σ.vertexTwo * z with hD
  by_cases h0 : D = 0
  · simp [h0]
  · have e : -(exp ((σ.θ₂ : ℂ) * I) * ((z - σ.vertexTwo) * conj D)) =
        σ.rotTwo z * (Complex.normSq D : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, rotTwo, disc, ← hD]
      field_simp
    rw [e, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]

theorem sum_inv_of_flat (h : σ.curv = .flat) : (1 / σ.p₁ + 1 / σ.p₂ + 1 / σ.p₃ : ℝ) = 1 := by
  rcases σ.angle_cond with ⟨h', -⟩ | ⟨-, hs⟩ | ⟨h', -⟩
  · rw [h] at h'
    exact absurd h' (by decide)
  · exact hs
  · rw [h] at h'
    exact absurd h' (by decide)

def toEuclidShape (h : σ.curv = .flat) : Geometry.Euclidean.EuclidShape where
  p₁ := σ.p₁
  p₂ := σ.p₂
  p₃ := σ.p₃
  two_le_p₁ := σ.two_le_p₁
  two_le_p₂ := σ.two_le_p₂
  two_le_p₃ := σ.two_le_p₃
  sum_inv := σ.sum_inv_of_flat h

section Flat

variable {σ}
variable (h : σ.curv = .flat)
include h

theorem eps_flat : σ.eps = 0 := by
  unfold eps
  rw [h]
  rfl

theorem sideTan_flat (a b c : ℝ) : σ.sideTan a b c = Real.sin c := by
  unfold sideTan
  rw [h]

theorem θ₁_flat : σ.θ₁ = (σ.toEuclidShape h).θ₁ := rfl

theorem θ₂_flat : σ.θ₂ = (σ.toEuclidShape h).θ₂ := rfl

theorem θ₃_flat : σ.θ₃ = (σ.toEuclidShape h).θ₃ := rfl

theorem vertexOne_flat : σ.vertexOne = (σ.toEuclidShape h).vertexOne := by
  rw [vertexOne, sideTan_flat h]
  rfl

theorem vertexTwo_flat : σ.vertexTwo = (σ.toEuclidShape h).vertexTwo := by
  rw [vertexTwo, sideTan_flat h]
  rfl

theorem plane_flat : σ.plane = univ := by
  ext z
  simp [plane, eps_flat h]

theorem disc_flat (v z : ℂ) : σ.disc v z = z - v := by
  simp [disc, eps_flat h]

theorem discInv_flat (v w : ℂ) : σ.discInv v w = w + v := by
  simp [discInv, eps_flat h]

theorem apexDisc_flat (v : ℂ) (r : ℝ) : σ.apexDisc v r = {z | ‖z - v‖ < r} := by
  ext z
  simp [apexDisc, eps_flat h, disc_flat h]

theorem rotOne_flat (z : ℂ) : σ.rotOne z = (σ.toEuclidShape h).rotOne z := by
  rw [rotOne, disc_flat h, vertexOne_flat h]
  rfl

theorem rotTwo_flat (z : ℂ) : σ.rotTwo z = (σ.toEuclidShape h).rotTwo z := by
  rw [rotTwo, disc_flat h, vertexTwo_flat h]
  rfl

theorem wallSide_flat (i : Fin 3) (z : ℂ) :
    σ.wallSide i z = (σ.toEuclidShape h).wallSide i z := by
  fin_cases i
  · rfl
  · rfl
  · change (-(exp ((σ.θ₂ : ℂ) * I) * ((z - σ.vertexTwo) *
      conj (1 - σ.eps * conj σ.vertexTwo * z)))).im = ((σ.toEuclidShape h).rotTwo z).im
    rw [eps_flat h, vertexTwo_flat h]
    simp only [ofReal_zero, zero_mul, sub_zero, map_one, mul_one]
    rfl

theorem triangle_flat : σ.triangle = (σ.toEuclidShape h).triangle := by
  ext z
  simp only [triangle, plane_flat h, mem_univ, true_and, wallSide_flat h]
  rfl

theorem foldWall_flat (i : Fin 3) :
    σ.foldWall i = {z | z ∈ (σ.toEuclidShape h).triangle ∧
      (σ.toEuclidShape h).wallSide i z = 0} := by
  ext z
  simp only [foldWall, triangle_flat h, wallSide_flat h, mem_ofPred_eq]

theorem refl_flat (i : Fin 3) (z : ℂ) : σ.refl i z = (σ.toEuclidShape h).refl i z := by
  fin_cases i
  · rfl
  · rfl
  · change σ.discInv σ.vertexTwo (σ.reflTwoAux z) = (σ.toEuclidShape h).vertexTwo +
      exp (-(2 * ((σ.toEuclidShape h).θ₂ : ℂ) * I)) * conj (z - (σ.toEuclidShape h).vertexTwo)
    rw [discInv_flat h, reflTwoAux, disc_flat h, vertexTwo_flat h, add_comm]
    rfl

theorem reflChart_flat (i : Fin 3) : σ.reflChart i = univ := by
  fin_cases i
  · rfl
  · rfl
  · ext z
    simp [reflChart, eps_flat h]

end Flat

end CompactShape

def _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.toCompactShape (σ : Geometry.Euclidean.EuclidShape) : CompactShape where
  curv := .flat
  p₁ := σ.p₁
  p₂ := σ.p₂
  p₃ := σ.p₃
  two_le_p₁ := σ.two_le_p₁
  two_le_p₂ := σ.two_le_p₂
  two_le_p₃ := σ.two_le_p₃
  angle_cond := Or.inr (Or.inl ⟨rfl, σ.sum_inv⟩)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.toCompactShape_curv (σ : Geometry.Euclidean.EuclidShape) : σ.toCompactShape.curv = .flat := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
