module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTriangleGeometrySphLifts
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.CStarAlgebra.Classes
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

namespace Sph

def discOneR (K : SphDatum) (r : ℝ) : Set ℂ :=
  {z | 1 + conj K.σ.vertexOne * z ≠ 0 ∧ ‖K.σ.rotOne z‖ < r}

def discTwoR (K : SphDatum) (r : ℝ) : Set ℂ :=
  {z | 1 + conj K.σ.vertexTwo * z ≠ 0 ∧ ‖K.σ.rotTwo z‖ < r}

def discThreeR (r : ℝ) : Set ℂ := {z | ‖z‖ < r}

structure SphLayout (K : SphDatum) where
  radOne : ℝ
  radTwo : ℝ
  radThree : ℝ
  radOne_pos : 0 < radOne
  radTwo_pos : 0 < radTwo
  radThree_pos : 0 < radThree
  radOne_le_apex : radOne ≤ K.D.apexRadius 0
  radTwo_le_apex : radTwo ≤ K.D.apexRadius 1
  radThree_le_apex : radThree ≤ K.D.apexRadius 2
  radOne_le_half : radOne ≤ 1 / 2
  radTwo_le_half : radTwo ≤ 1 / 2
  radThree_le_half : radThree ≤ 1 / 2
  discOne_slit : ∀ z ∈ discOneR K radOne, 1 + conj K.σ.vertexOne * z ∈ slitPlane
  discTwo_slit : ∀ z ∈ discTwoR K radTwo, 1 + conj K.σ.vertexTwo * z ∈ slitPlane
  discOne_den : ∀ z ∈ discOneR K radOne, ∀ θ : ℝ,
    1 - conj K.σ.vertexOne * (exp (θ * I) * discV K.σ.vertexOne z) ≠ 0
  discTwo_den : ∀ z ∈ discTwoR K radTwo, ∀ θ : ℝ,
    1 - conj K.σ.vertexTwo * (exp (θ * I) * discV K.σ.vertexTwo z) ≠ 0
  discOne_im_pos : ∀ z ∈ discOneR K radOne, 0 < z.im
  disjoint_one_two : Disjoint (discOneR K radOne) (discTwoR K radTwo)
  disjoint_one_three : Disjoint (discOneR K radOne) (discThreeR radThree)
  disjoint_two_three : Disjoint (discTwoR K radTwo) (discThreeR radThree)
  disjoint_two_mirror : ∀ z ∈ discTwoR K radTwo, conj z ∉ discOneR K radOne
  disjoint_three_mirror : ∀ z ∈ discThreeR radThree, conj z ∉ discOneR K radOne
  discOne_sector : ∀ z ∈ discOneR K radOne, 0 ≤ arg (K.σ.rotOne z) →
    arg (K.σ.rotOne z) ≤ K.σ.θ₁ → z ∈ K.σ.triangle
  discTwo_sector : ∀ z ∈ discTwoR K radTwo, 0 ≤ arg (K.σ.rotTwo z) →
    arg (K.σ.rotTwo z) ≤ K.σ.θ₂ → z ∈ K.σ.triangle
  discThree_sector : ∀ z ∈ discThreeR radThree, 0 ≤ arg z → arg z ≤ K.σ.θ₃ → z ∈ K.σ.triangle
  triangle_sector_one : ∀ z ∈ K.σ.triangle, z ∈ discOneR K radOne → z ≠ K.σ.vertexOne →
    0 ≤ arg (K.σ.rotOne z) ∧ arg (K.σ.rotOne z) ≤ K.σ.θ₁
  triangle_sector_two : ∀ z ∈ K.σ.triangle, z ∈ discTwoR K radTwo → z ≠ K.σ.vertexTwo →
    0 ≤ arg (K.σ.rotTwo z) ∧ arg (K.σ.rotTwo z) ≤ K.σ.θ₂
  triangle_sector_three : ∀ z ∈ K.σ.triangle, z ∈ discThreeR radThree → z ≠ 0 →
    0 ≤ arg z ∧ arg z ≤ K.σ.θ₃
  patchZero : Set ℂ
  patchOne : Set ℂ
  patchTwo : Set ℂ
  isOpen_patchZero : IsOpen patchZero
  isOpen_patchOne : IsOpen patchOne
  isOpen_patchTwo : IsOpen patchTwo
  patchZero_spec : ∀ z ∈ patchZero, z ∈ K.D.V 0 ∧ (K.D.f z).re < -(3 / 2) ∧ conj z ∈ patchZero
  patchOne_spec : ∀ z ∈ patchOne,
    z ∈ K.D.V 1 ∧ 3 / 2 < (K.D.f z).re ∧ K.σ.refl 1 z ∈ patchOne
  patchTwo_spec : ∀ z ∈ patchTwo, z ∈ K.D.V 2 ∧ -(3 / 2) < (K.D.f z).re ∧
    (K.D.f z).re < 3 / 2 ∧ normSq (K.D.f z) < 25 / 4 ∧ K.σ.refl 2 z ∈ patchTwo
  patchZero_out : ∀ z ∈ patchZero, z ∉ K.σ.triangle → conj z ∈ K.σ.openTriangle
  patchOne_out : ∀ z ∈ patchOne, z ∉ K.σ.triangle → K.σ.refl 1 z ∈ K.σ.openTriangle
  patchTwo_out : ∀ z ∈ patchTwo, z ∉ K.σ.triangle → K.σ.refl 2 z ∈ K.σ.openTriangle
  main_ne : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    z ≠ 0 ∧ z ≠ K.σ.vertexOne ∧ z ≠ K.σ.vertexTwo
  main_slit : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    1 + conj K.σ.vertexOne * z ∈ slitPlane ∧ 1 + conj K.σ.vertexTwo * z ∈ slitPlane
  main_conj : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    conj z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo → z ∈ patchZero
  main_mirror : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    conj z ∉ discOneR K radOne
  main_window_one : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    z ∈ discOneR K radOne → -(K.σ.θ₁ / 2) < arg (K.σ.rotOne z) ∧
      arg (K.σ.rotOne z) < 3 * K.σ.θ₁ / 2
  main_window_two : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    z ∈ discTwoR K radTwo → -(K.σ.θ₂ / 2) < arg (K.σ.rotTwo z) ∧
      arg (K.σ.rotTwo z) < 3 * K.σ.θ₂ / 2
  main_window_three : ∀ z ∈ K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo,
    z ∈ discThreeR radThree → -(K.σ.θ₃ / 2) < arg z ∧ arg z < 3 * K.σ.θ₃ / 2
  rotTwo_vertexOne_real : exp (-(2 * (K.σ.θ₂ : ℂ) * I)) *
    conj (discV K.σ.vertexTwo K.σ.vertexOne) = discV K.σ.vertexTwo K.σ.vertexOne
  patchTwo_window : ∀ z ∈ patchTwo,
    |psiS K.σ.vertexOne z + psiS K.σ.vertexOne (K.σ.refl 2 z) - psiS K.σ.vertexTwo z -
      psiS K.σ.vertexTwo (K.σ.refl 2 z) - 2 * arg (1 + K.σ.vertexTwo * K.σ.vertexOne)| <
        Real.pi
  cover : K.σ.triangle \ {0} ⊆ (K.σ.openTriangle ∪ patchZero ∪ patchOne ∪ patchTwo) ∪
    discOneR K radOne ∪ discTwoR K radTwo ∪ discThreeR radThree

namespace SphLayout

variable {K : SphDatum} (L : SphLayout K)

def mainSet : Set ℂ := K.σ.openTriangle ∪ L.patchZero ∪ L.patchOne ∪ L.patchTwo

def discOne : Set ℂ := discOneR K L.radOne

def discTwo : Set ℂ := discTwoR K L.radTwo

def discThree : Set ℂ := discThreeR L.radThree

def discOneMirror : Set ℂ := {z | conj z ∈ L.discOne}

end SphLayout

end Sph

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert
