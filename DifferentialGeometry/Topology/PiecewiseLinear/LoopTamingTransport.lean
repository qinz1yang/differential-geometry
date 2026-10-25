import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Augment
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import DifferentialGeometry.Topology.Handle.Manifold
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundarySphere
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Compression
import DifferentialGeometry.Topology.PiecewiseLinear.PLPieceAtlas

set_option autoImplicit false

noncomputable section
open Set Topology
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology
universe u

theorem plPresentation_of_plPieceAtlas_set {X : Type u} [TopologicalSpace X] [T2Space X]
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

end DifferentialGeometry.RicciFlow.LongTime
