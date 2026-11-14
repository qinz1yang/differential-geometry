module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Compression
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology
universe u

theorem plPresentation_of_plPieceAtlas_set_of_isTriangulationOrientable {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] {Y : Set X}
    (hA : ∃ A : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X,
      letI := A
      HasGroupoid X (plGroupoid 3) ∧
        ∃ N : ℕ, Nonempty (PLPieceIn (EuclideanSpace ℝ (Fin N)) 3 X Y))
    (hO : IsTriangulationOrientable X) :
    ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
      (_ : Finite K.faces) (h : K.space ≃ₜ X), IsCombinatorialManifold 3 K ∧ IsOrientable 3 K ∧
        IsPolyhedron (((↑) : K.space → EuclideanSpace ℝ (Fin N)) '' (h ⁻¹' Y)) :=
  _root_.DifferentialGeometry.Topology.PiecewiseLinear.plPresentation_of_plPieceAtlas_set hA hO

end DifferentialGeometry.Topology.PiecewiseLinear
